/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionVerifier
import PNP.BoundedDepthFregeAndInterpolation
import PNP.AlekhnovichRazborovReductionCore

/-!
# Alekhnovich–Razborov: Parameterized `W[P]`-Hardness Transfer for Automating Resolution

This module develops the parameterized-complexity side of Michael Alekhnovich and Alexander A.
Razborov, *Resolution is not automatizable unless `W[P]` is tractable* (*FOCS 2001*;
*SIAM J. Comput.* 38(4):1347–1363, 2008), over clocked `BinaryMachine` verifiers:

1. **Section 1 (Parameterized Languages, `FPT`, and `XP`):** `ParamLang`, machine-level
   fixed-parameter tractability `InFPT` (time `f(k) · (|x| + 1) ^ c`) and slice-wise
   polynomial time `InXP`, with `inFPT_of_inP` and `inXP_of_inFPT`.
2. **Section 2 (Weighted Monotone Circuit Satisfiability):** Hamming `weight`,
   `HasWeightLeSat C k`, the monotone exact-weight upgrade `hasWeightLeSat_iff_weight_eq`
   (via `MonotoneCircuit.eval_monotone`), an injective binary instance encoding `encWMC`, the
   canonical `W[P]`-complete parameterized language `wmcsatParamLang`, and the gap promise pair
   (`GapWMCYes`, `GapWMCNo γ`).
3. **Section 3 (Gap Transfer from Polynomial Automatability):** `PolyGapReducible V yes no`
   formalizes polynomial-time reductions whose `yes` images have short `V`-proofs and whose `no`
   images only have proofs longer than any prescribed polynomial clock. The fully machine-level
   theorem `automatable_polyGapReducible_promiseInP` runs a bounded automator through
   `core_evalTransducerBounded` and the verifier through `core_runTotalBMProgBool`, deciding the
   promise problem in polynomial time. Consequences: `automating_treeRes_poly_implies_wp_in_fpt`
   (`WeightedMonotoneCircuitSAT ∈ FPT` from any automatable verifier admitting the
   Alekhnovich–Razborov gap reduction), its promise-gap form, and the `dagResVerifier` instance.
4. **Section 4 (Critical Clauses and the `m ^ k` Selector Lower Bound):** every clause whose
   removal makes a CNF satisfiable must occur as a leaf of every tree-like refutation
   (`critical_mem_leafClauses`). For the selector formula `selectorCNF k m` (`k` rows of `m`
   selector variables plus all `m ^ k` row-choice blocking clauses), every tree-like refutation
   has size `≥ m ^ k` (`selectorCNF_treeRes_size_ge`). Since that formula lists all `m ^ k`
   blocking clauses, this bound is only linear in its size.
5. **Section 5 (Polynomial-Size `|F| ^ {Ω(k)}` Amplification):** the blown-up pigeonhole formula
   `bphpCNF k m` of `PNP.AlekhnovichRazborovReductionCore` has size
   `≤ (k + 1) + (k + 1) ^ 2 · k · m ^ 2` and every tree-like refutation has size `≥ m ^ ⌊k / 2⌋`
   (`ar_amplification_poly_size_superpoly`): a genuinely super-polynomial `m ^ {Ω(k)}` gap from a
   polynomial-size formula, which is the amplification behaviour behind the `no`-case of the
   Alekhnovich–Razborov reduction.

## Scope

The full Alekhnovich–Razborov reduction combines restricted pigeonhole principles over bipartite
expanders with specific degree and expansion parameters, a gap amplification for weighted
monotone circuit satisfiability, and a randomized choice of expander (their conclusion is
`W[P] ⊆ co-RFPT`; a deterministic `W[P] ⊆ FPT` version requires explicit expanders with those
parameters). This module does **not** construct that reduction: it states its output interface
explicitly as the hypothesis `PolyGapReducible` (no axioms are introduced), fully proves the
machine-level transfer from automatability, and fully proves the polynomial-size super-polynomial
tree-like amplification gadget.

## Prior Art & Attribution

- Michael Alekhnovich and Alexander A. Razborov (2001/2008), *Resolution is not automatizable
  unless `W[P]` is tractable*.
- Albert Atserias and Moritz Müller (*FOCS 2019* / *J. ACM* 2020): `NP`-hardness of automating
  resolution, mechanized in `PNP.ResolutionAutomatabilityHardness`, whose bounded-automator
  composition pattern this module follows.
- Rodney G. Downey and Michael R. Fellows, *Parameterized Complexity* (1999), for `FPT`, `XP`,
  and `W[P]` via weighted monotone circuit satisfiability.
- Complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/SizeWidth.lean`)
  and `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlekhnovichRazborovWPHardness

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.HeytingRefutationLattice (fstWord sndWord pairWord fstWord_pairWord sndWord_pairWord)
open PNP.BoundedDepthFregeAndInterpolation (MonoWire MonoGate MonotoneCircuit)
open PNP.FiniteSearch (Assignment)

/-! ## Section 1: Parameterized Languages, `FPT`, and `XP` -/

/-- A parameterized binary language: a decision problem together with a parameter map. -/
structure ParamLang where
  -- Underlying binary decision problem.
  lang : BWord → Bool
  -- Parameter extracted from each input word.
  param : BWord → Nat

/-- Machine-level fixed-parameter tractability: one `BinaryMachine` program decides `P.lang x`
within `f (P.param x) * (x.length + 1) ^ c` steps for a fixed exponent `c`. -/
def InFPT (P : ParamLang) : Prop :=
  ∃ (p : BinaryMachine.Program) (f : Nat → Nat) (c : Nat),
    ∀ x : BWord, BinaryMachine.evaluate p x (f (P.param x) * (x.length + 1) ^ c) = some (P.lang x)

/-- Machine-level slice-wise polynomial time: the exponent may depend on the parameter. -/
def InXP (P : ParamLang) : Prop :=
  ∃ (p : BinaryMachine.Program) (f g : Nat → Nat),
    ∀ x : BWord,
      BinaryMachine.evaluate p x (f (P.param x) * (x.length + 1) ^ g (P.param x)) = some (P.lang x)

/-- Polynomial time is fixed-parameter tractable for every parameterization. -/
theorem inFPT_of_inP {P : ParamLang} (h : SATCertificate.InP P.lang) : InFPT P := by
  obtain ⟨p, c, k, hp⟩ := h
  exact ⟨p, fun _ => c, k, hp⟩

/-- Fixed-parameter tractability implies slice-wise polynomial time. -/
theorem inXP_of_inFPT {P : ParamLang} (h : InFPT P) : InXP P := by
  obtain ⟨p, f, c, hp⟩ := h
  exact ⟨p, f, fun _ => c, hp⟩

/-! ## Section 2: Weighted Monotone Circuit Satisfiability -/

/-- Hamming weight of an assignment: the number of variables set to `true`. -/
def weight {n : Nat} (α : Assignment n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => α i = true)).card

/-- The weight of an assignment over `n` variables is at most `n`. -/
theorem weight_le {n : Nat} (α : Assignment n) : weight α ≤ n := by
  unfold weight
  calc (Finset.univ.filter (fun i : Fin n => α i = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Indicator assignment of a finite set of variables. -/
def indicator {n : Nat} (S : Finset (Fin n)) : Assignment n :=
  fun i => decide (i ∈ S)

/-- The weight of an indicator assignment is the cardinality of the set. -/
theorem weight_indicator {n : Nat} (S : Finset (Fin n)) : weight (indicator S) = S.card := by
  unfold weight indicator
  congr 1
  ext i
  simp

/-- `C` accepts some input of Hamming weight at most `k`. -/
def HasWeightLeSat {n : Nat} (C : MonotoneCircuit n) (k : Nat) : Prop :=
  ∃ α : Assignment n, weight α ≤ k ∧ C.eval α = true

/-- `HasWeightLeSat` is decidable by exhaustive search over all assignments. -/
instance instDecidableHasWeightLeSat {n : Nat} (C : MonotoneCircuit n) (k : Nat) :
    Decidable (HasWeightLeSat C k) := by
  unfold HasWeightLeSat
  infer_instance

/-- `HasWeightLeSat` is monotone in the weight bound. -/
theorem HasWeightLeSat.mono {n : Nat} {C : MonotoneCircuit n} {k k' : Nat}
    (h : HasWeightLeSat C k) (hk : k ≤ k') : HasWeightLeSat C k' := by
  obtain ⟨α, hw, hC⟩ := h
  exact ⟨α, Nat.le_trans hw hk, hC⟩

/-- Monotone exact-weight upgrade: for `k ≤ n`, a monotone circuit accepts an input of weight
`≤ k` iff it accepts an input of weight exactly `k`. -/
theorem hasWeightLeSat_iff_weight_eq {n : Nat} (C : MonotoneCircuit n) {k : Nat} (hk : k ≤ n) :
    HasWeightLeSat C k ↔ ∃ α : Assignment n, weight α = k ∧ C.eval α = true := by
  constructor
  · rintro ⟨α, hw, hC⟩
    have hsub : Finset.univ.filter (fun i : Fin n => α i = true) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hnt : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
    obtain ⟨u, hsu, _, hcard⟩ := Finset.exists_subsuperset_card_eq hsub hw hnt
    refine ⟨indicator u, by rw [weight_indicator, hcard], ?_⟩
    refine C.eval_monotone (fun v hv => ?_) hC
    have hvu : v ∈ u := hsu (by simp [hv])
    simp [indicator, hvu]
  · rintro ⟨α, hw, hC⟩
    exact ⟨α, Nat.le_of_eq hw, hC⟩

/-- Binary encoding of a monotone wire. -/
def encMonoWire {n : Nat} : MonoWire n → BWord
  | .const b => [false, false, b]
  | .var v => false :: true :: unary v.val
  | .gate idx => true :: unary idx

/-- Binary encoding of a monotone gate. -/
def encMonoGate {n : Nat} : MonoGate n → BWord
  | .and l r => false :: pairWord (encMonoWire l) (encMonoWire r)
  | .or l r => true :: pairWord (encMonoWire l) (encMonoWire r)

/-- Binary encoding of a list of monotone gates. -/
def encGateList {n : Nat} : List (MonoGate n) → BWord
  | [] => [false]
  | g :: gs => true :: pairWord (encMonoGate g) (encGateList gs)

/-- `unary` is injective. -/
theorem unary_inj {a b : Nat} (h : unary a = unary b) : a = b := by
  have := congrArg List.length h
  simp only [unary_length] at this
  omega

/-- `pairWord` is injective in both components. -/
theorem pairWord_inj {a b a' b' : BWord} (h : pairWord a b = pairWord a' b') : a = a' ∧ b = b' := by
  have h1 := congrArg fstWord h
  have h2 := congrArg sndWord h
  simp only [fstWord_pairWord, sndWord_pairWord] at h1 h2
  exact ⟨h1, h2⟩

/-- `encMonoWire` is injective. -/
theorem encMonoWire_inj {n : Nat} {w₁ w₂ : MonoWire n} (h : encMonoWire w₁ = encMonoWire w₂) :
    w₁ = w₂ := by
  cases w₁ with
  | const b₁ =>
      cases w₂ with
      | const b₂ => simp only [encMonoWire, List.cons.injEq, and_true, true_and] at h; rw [h]
      | var v₂ => simp [encMonoWire] at h
      | gate i₂ => simp [encMonoWire] at h
  | var v₁ =>
      cases w₂ with
      | const b₂ => simp [encMonoWire] at h
      | var v₂ =>
          simp only [encMonoWire, List.cons.injEq, true_and] at h
          rw [Fin.ext (unary_inj h)]
      | gate i₂ => simp [encMonoWire] at h
  | gate i₁ =>
      cases w₂ with
      | const b₂ => simp [encMonoWire] at h
      | var v₂ => simp [encMonoWire] at h
      | gate i₂ =>
          simp only [encMonoWire, List.cons.injEq, true_and] at h
          rw [unary_inj h]

/-- `encMonoGate` is injective. -/
theorem encMonoGate_inj {n : Nat} {g₁ g₂ : MonoGate n} (h : encMonoGate g₁ = encMonoGate g₂) :
    g₁ = g₂ := by
  cases g₁ with
  | and l₁ r₁ =>
      cases g₂ with
      | and l₂ r₂ =>
          simp only [encMonoGate, List.cons.injEq, true_and] at h
          obtain ⟨hl, hr⟩ := pairWord_inj h
          rw [encMonoWire_inj hl, encMonoWire_inj hr]
      | or l₂ r₂ => simp [encMonoGate] at h
  | or l₁ r₁ =>
      cases g₂ with
      | and l₂ r₂ => simp [encMonoGate] at h
      | or l₂ r₂ =>
          simp only [encMonoGate, List.cons.injEq, true_and] at h
          obtain ⟨hl, hr⟩ := pairWord_inj h
          rw [encMonoWire_inj hl, encMonoWire_inj hr]

/-- `encGateList` is injective. -/
theorem encGateList_inj {n : Nat} :
    ∀ {gs₁ gs₂ : List (MonoGate n)}, encGateList gs₁ = encGateList gs₂ → gs₁ = gs₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encGateList] at h
  | _ :: _, [], h => by simp [encGateList] at h
  | g₁ :: gs₁, g₂ :: gs₂, h => by
      simp only [encGateList, List.cons.injEq, true_and] at h
      obtain ⟨hg, hgs⟩ := pairWord_inj h
      rw [encMonoGate_inj hg, encGateList_inj hgs]

/-- An instance `(C, k)` of weighted monotone circuit satisfiability over `n` inputs. -/
structure WMCInstance where
  -- Number of circuit inputs.
  n : Nat
  -- Monotone circuit over `n` inputs.
  circuit : MonotoneCircuit n
  -- Weight parameter.
  k : Nat

/-- Binary encoding of a weighted monotone circuit satisfiability instance. -/
def encWMC (I : WMCInstance) : BWord :=
  pairWord (unary I.n)
    (pairWord (unary I.k) (pairWord (encGateList I.circuit.gates) (encMonoWire I.circuit.output)))

/-- `encWMC` is injective. -/
theorem encWMC_inj {I J : WMCInstance} (h : encWMC I = encWMC J) : I = J := by
  obtain ⟨n₁, ⟨gs₁, o₁⟩, k₁⟩ := I
  obtain ⟨n₂, ⟨gs₂, o₂⟩, k₂⟩ := J
  simp only [encWMC] at h
  obtain ⟨hn, h⟩ := pairWord_inj h
  obtain ⟨hk, h⟩ := pairWord_inj h
  obtain ⟨hgs, ho⟩ := pairWord_inj h
  have hn' := unary_inj hn
  subst hn'
  rw [unary_inj hk, encGateList_inj hgs, encMonoWire_inj ho]

/-- The canonical `W[P]`-complete parameterized language `WeightedMonotoneCircuitSAT`: an input
word is accepted iff it encodes `(C, k)` with `C` accepting some input of weight `≤ k`; the
parameter is `k`. -/
noncomputable def wmcsatParamLang : ParamLang :=
  haveI : ∀ x : BWord, Decidable (∃ I : WMCInstance, encWMC I = x) := fun _ => Classical.propDecidable _
  { lang := fun x => if h : ∃ I : WMCInstance, encWMC I = x then
      decide (HasWeightLeSat h.choose.circuit h.choose.k) else false
    param := fun x => if h : ∃ I : WMCInstance, encWMC I = x then h.choose.k else 0 }

/-- `wmcsatParamLang` decides `HasWeightLeSat` on encoded instances. -/
theorem wmcsatParamLang_lang_enc_iff (I : WMCInstance) :
    wmcsatParamLang.lang (encWMC I) = true ↔ HasWeightLeSat I.circuit I.k := by
  have key : ∀ J : WMCInstance, J = I →
      (HasWeightLeSat J.circuit J.k ↔ HasWeightLeSat I.circuit I.k) := by
    rintro J rfl
    rfl
  simp only [wmcsatParamLang]
  split
  · rename_i h
    rw [decide_eq_true_iff]
    exact key _ (encWMC_inj h.choose_spec)
  · rename_i h
    exact absurd ⟨I, rfl⟩ h

/-- The parameter of an encoded instance is its weight bound. -/
theorem wmcsatParamLang_param_enc (I : WMCInstance) : wmcsatParamLang.param (encWMC I) = I.k := by
  simp only [wmcsatParamLang]
  split
  · rename_i h
    exact congrArg WMCInstance.k (encWMC_inj h.choose_spec)
  · rename_i h
    exact absurd ⟨I, rfl⟩ h

/-- Words that encode no instance are rejected. -/
theorem wmcsatParamLang_lang_of_not_enc {x : BWord} (h : ¬ ∃ I : WMCInstance, encWMC I = x) :
    wmcsatParamLang.lang x = false := by
  simp only [wmcsatParamLang]
  split
  · rename_i h'
    exact absurd h' h
  · rfl

/-- Gap `yes` instances: encodings of `(C, k)` with `C` accepting an input of weight `≤ k`. -/
def GapWMCYes (x : BWord) : Prop :=
  ∃ I : WMCInstance, encWMC I = x ∧ HasWeightLeSat I.circuit I.k

/-- Gap `no` instances with gap `γ`: encodings of `(C, k)` with `C` rejecting every input of
weight `≤ γ * k`. -/
def GapWMCNo (γ : Nat) (x : BWord) : Prop :=
  ∃ I : WMCInstance, encWMC I = x ∧ ¬ HasWeightLeSat I.circuit (γ * I.k)

/-- For `γ ≥ 1` the gap promise sets are disjoint. -/
theorem gapWMC_disjoint {γ : Nat} (hγ : 1 ≤ γ) {x : BWord} (hy : GapWMCYes x)
    (hn : GapWMCNo γ x) : False := by
  obtain ⟨I, hI, hsat⟩ := hy
  obtain ⟨J, hJ, hunsat⟩ := hn
  have hIJ : I = J := encWMC_inj (hI.trans hJ.symm)
  subst hIJ
  exact hunsat (hsat.mono (by simpa using Nat.mul_le_mul_right I.k hγ))

/-- `yes` instances of `wmcsatParamLang` are exactly the gap `yes` instances. -/
theorem wmcsatParamLang_true_iff (x : BWord) : wmcsatParamLang.lang x = true ↔ GapWMCYes x := by
  constructor
  · intro h
    by_cases hx : ∃ I : WMCInstance, encWMC I = x
    · obtain ⟨I, rfl⟩ := hx
      exact ⟨I, rfl, (wmcsatParamLang_lang_enc_iff I).mp h⟩
    · rw [wmcsatParamLang_lang_of_not_enc hx] at h
      cases h
  · rintro ⟨I, rfl, h⟩
    exact (wmcsatParamLang_lang_enc_iff I).mpr h

/-! ## Section 3: Gap Transfer from Polynomial Automatability -/

/-- Polynomial gap reducibility of a promise problem `(yes, no)` to refutation sizes of `V`: for
every polynomial clock `(c, k)` there are polynomial-time maps `red` (instance) and `sz` (unary
size budget) such that `yes` images have `V`-proofs of length `≤ |sz x|`, while every `V`-proof of
a `no` image is longer than the output bound of a `c * (|red x| + |sz x| + 1) ^ k` clocked run. -/
def PolyGapReducible (V : CookReckhowVerifier) (yes no : BWord → Prop) : Prop :=
  ∀ c k : Nat, ∃ red sz : BWord → BWord, CorePolyTimeFn red ∧ CorePolyTimeFn sz ∧
    (∀ x : BWord, yes x → ∃ π : BWord, π.length ≤ (sz x).length ∧ V.accepts (red x) π = true) ∧
    (∀ x : BWord, no x → ∀ π : BWord, V.accepts (red x) π = true →
      (pairProof (red x) (sz x)).length + c * ((red x).length + (sz x).length + 1) ^ k + 2 <
        π.length)

/-- A promise problem `(yes, no)` is solvable in polynomial time. -/
def PromiseInP (yes no : BWord → Prop) : Prop :=
  ∃ D : BWord → Bool, SATCertificate.InP D ∧ (∀ x, yes x → D x = true) ∧ (∀ x, no x → D x = false)

/-- Monotonicity of `evalTransducer` in its fuel. -/
private theorem evalTransducer_mono' {p : BinaryMachine.Program} {x w : BWord} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : evalTransducer p x t₁ = some w) : evalTransducer p x t₂ = some w := by
  rw [evalTransducer_spec] at h ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := h
  exact ⟨t, Nat.le_trans ht hle, fin, hex, ho⟩

/-- **Gap transfer:** if `V` is automatable and `(yes, no)` polynomially gap-reduces to `V`, the
promise problem is decidable in polynomial time. The decider runs the bounded automator on
`(red x, sz x)` for a polynomial clock and checks the returned word with `V`. -/
theorem automatable_polyGapReducible_promiseInP {V : CookReckhowVerifier} {yes no : BWord → Prop}
    (hA : Automatable V) (hR : PolyGapReducible V yes no) : PromiseInP yes no := by
  obtain ⟨prog, c, k, hb⟩ := automatable_implies_boundedAutomatable hA
  obtain ⟨red, sz, hred, hsz, hyes, hno⟩ := hR c k
  let budW : BWord → BWord := fun x =>
    List.replicate (c * ((red x ++ sz x).length + 1) ^ k) true
  have hbud : CorePolyTimeFn budW := core_comp (core_polyBudget c k) (core_append hred hsz)
  let pfRun : BWord → BWord := fun x =>
    (evalTransducer prog (pairProof (red x) (sz x)) ((budW x).length + 1)).getD []
  have hpf : CorePolyTimeFn pfRun :=
    core_evalTransducerBounded hbud (core_pairProof_of hred hsz) prog
  let D : BWord → Bool := fun x => V.accepts (red x) (pfRun x)
  have hD : CorePolyTimeFn (fun x => [D x]) := by
    refine (core_runTotalBMProgBool V.total (core_pairProof_of hred hpf)).of_eq fun x => ?_
    congr 1
    simp only [D]
    by_cases hacc : V.accepts (red x) (pfRun x) = true
    · rw [hacc]
      exact decide_eq_true ((ClockedVerifierFor.accepts_eq_true_iff V _ _).mp hacc)
    · rw [Bool.not_eq_true] at hacc
      rw [hacc, decide_eq_false_iff_not]
      intro hev
      rw [← ClockedVerifierFor.accepts_eq_true_iff] at hev
      rw [hev] at hacc
      cases hacc
  refine ⟨D, corePolyTimeFn_bool_to_inP hD, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨π, hπlen, hπacc⟩ := hyes x hx
    obtain ⟨pf, hpfacc, hev⟩ := hb (red x) π (sz x) hπlen hπacc
    have hle : c * ((red x).length + (sz x).length + 1) ^ k ≤ (budW x).length + 1 := by
      simp only [budW, List.length_replicate, List.length_append]
      omega
    have hrun : pfRun x = pf := by
      simp only [pfRun, evalTransducer_mono' hle hev, Option.getD_some]
    simp only [D, hrun, hpfacc]
  · cases hDx : D x with
    | false => rfl
    | true =>
        exfalso
        have hlenle : (pfRun x).length ≤
            (pairProof (red x) (sz x)).length + ((budW x).length + 1) + 1 := by
          simp only [pfRun]
          cases hev : evalTransducer prog (pairProof (red x) (sz x)) ((budW x).length + 1) with
          | none => simp
          | some w => simpa using DAGResolutionWordCore.evalTransducer_output_length_le hev
        have hlt := hno x hx (pfRun x) hDx
        simp only [budW, List.length_replicate, List.length_append] at hlenle
        omega

/-- **Gap transfer for parameterized languages:** an automatable verifier admitting a polynomial
gap reduction from `(P.lang = true, P.lang = false)` places `P` in `FPT` (indeed in `P`). -/
theorem automatable_gapReducible_implies_inFPT {V : CookReckhowVerifier} (P : ParamLang)
    (hA : Automatable V)
    (hR : PolyGapReducible V (fun x => P.lang x = true) (fun x => P.lang x = false)) :
    InFPT P := by
  obtain ⟨D, hD, hy, hn⟩ := automatable_polyGapReducible_promiseInP hA hR
  have hDeq : D = P.lang := by
    funext x
    cases h : P.lang x with
    | false => exact hn x h
    | true => exact hy x h
  exact inFPT_of_inP (hDeq ▸ hD)

/-- **Alekhnovich–Razborov transfer (`automating_treeRes_poly_implies_wp_in_fpt`):** if a
resolution-style verifier `V` (tree-like or DAG-like) is polynomially automatable and
`WeightedMonotoneCircuitSAT` polynomially gap-reduces to `V`-refutation sizes, then
`WeightedMonotoneCircuitSAT ∈ FPT`, i.e. `W[P] ⊆ FPT` for its canonical complete problem. -/
theorem automating_treeRes_poly_implies_wp_in_fpt (V : CookReckhowVerifier) (hA : Automatable V)
    (hR : PolyGapReducible V (fun x => wmcsatParamLang.lang x = true)
      (fun x => wmcsatParamLang.lang x = false)) :
    InFPT wmcsatParamLang :=
  automatable_gapReducible_implies_inFPT wmcsatParamLang hA hR

/-- **Promise-gap form:** an automatable verifier admitting a polynomial gap reduction from the
gap-`γ` weighted monotone circuit promise problem solves that promise problem in polynomial
time. -/
theorem automating_poly_solves_gapWMC (V : CookReckhowVerifier) (γ : Nat) (hA : Automatable V)
    (hR : PolyGapReducible V GapWMCYes (GapWMCNo γ)) : PromiseInP GapWMCYes (GapWMCNo γ) :=
  automatable_polyGapReducible_promiseInP hA hR

/-- **DAG-resolution instance:** polynomial automatability of `dagResVerifier` together with an
Alekhnovich–Razborov gap reduction places `WeightedMonotoneCircuitSAT` in `FPT`. -/
theorem automating_dagRes_poly_implies_wp_in_fpt (hA : Automatable DAGResolutionVerifier.dagResVerifier)
    (hR : PolyGapReducible DAGResolutionVerifier.dagResVerifier
      (fun x => wmcsatParamLang.lang x = true) (fun x => wmcsatParamLang.lang x = false)) :
    InFPT wmcsatParamLang :=
  automating_treeRes_poly_implies_wp_in_fpt _ hA hR

/-! ## Section 4: Critical Clauses and the `m ^ k` Selector Lower Bound -/

/-- Leaf (axiom) clauses of a tree-like resolution derivation, in left-to-right order. -/
def leafClauses {n : Nat} : TreeResTree n → List (Clause n)
  | .leaf c => [c]
  | .resolve _ _ l r => leafClauses l ++ leafClauses r

/-- The number of leaf clauses equals `TreeResTree.leaves`. -/
theorem leafClauses_length {n : Nat} (t : TreeResTree n) : (leafClauses t).length = t.leaves := by
  induction t with
  | leaf c => rfl
  | resolve v c l r ihL ihR => simp only [leafClauses, List.length_append, TreeResTree.leaves, ihL, ihR]

/-- Every leaf clause of a valid derivation from `cnf` is a clause of `cnf`. -/
theorem mem_of_leafClauses {n : Nat} {cnf : CNF n} :
    ∀ {t : TreeResTree n}, t.isValid cnf = true → ∀ c ∈ leafClauses t, c ∈ cnf
  | .leaf d, hv, c, hc => by
      simp only [leafClauses, List.mem_singleton] at hc
      subst hc
      simpa [TreeResTree.isValid] using hv
  | .resolve v d l r, hv, c, hc => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hl, hr⟩, _⟩, _⟩, _⟩, _⟩ := hv
      simp only [leafClauses, List.mem_append] at hc
      rcases hc with hc | hc
      · exact mem_of_leafClauses hl c hc
      · exact mem_of_leafClauses hr c hc

/-- Validity of a tree-like derivation depends only on membership of its leaf clauses. -/
theorem isValid_of_leafClauses {n : Nat} {cnf cnf' : CNF n} :
    ∀ {t : TreeResTree n}, t.isValid cnf = true → (∀ c ∈ leafClauses t, c ∈ cnf') →
      t.isValid cnf' = true
  | .leaf d, _, h => by
      simpa [TreeResTree.isValid, leafClauses] using h
  | .resolve v d l r, hv, h => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv ⊢
      obtain ⟨⟨⟨⟨⟨hl, hr⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hv
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, h1⟩, h2⟩, h3⟩, h4⟩
      · exact isValid_of_leafClauses hl fun c hc => h c (by simp [leafClauses, hc])
      · exact isValid_of_leafClauses hr fun c hc => h c (by simp [leafClauses, hc])

/-- A clause `c` is critical in `cnf` if some assignment satisfies every other clause of `cnf`. -/
def CriticalClause {n : Nat} (cnf : CNF n) (c : Clause n) : Prop :=
  ∃ a : Assignment n, ∀ d ∈ cnf, d ≠ c → Clause.eval d a = true

/-- Every critical clause occurs as a leaf of every tree-like refutation. -/
theorem critical_mem_leafClauses {n : Nat} {cnf : CNF n} {c : Clause n}
    (hc : CriticalClause cnf c) (π : TreeResProof cnf) : c ∈ leafClauses π.tree := by
  by_contra hnot
  obtain ⟨a, ha⟩ := hc
  let cnf' : CNF n := cnf.filter (fun d => decide (d ≠ c))
  have hv' : π.tree.isValid cnf' = true := by
    refine isValid_of_leafClauses π.valid fun d hd => ?_
    have hdc : d ≠ c := fun h => hnot (h ▸ hd)
    exact List.mem_filter.mpr ⟨mem_of_leafClauses π.valid d hd, by simpa using hdc⟩
  have hunsat := treeRes_sound hv' π.root_nil a
  have hsat : CNF.eval cnf' a = true := by
    rw [CNF.eval_eq_true_iff]
    intro d hd
    obtain ⟨hdmem, hdne⟩ := List.mem_filter.mp hd
    exact ha d hdmem (by simpa using hdne)
  rw [hsat] at hunsat
  cases hunsat

/-- A set of critical clauses lower-bounds the number of leaves of every tree-like refutation. -/
theorem card_le_leaves_of_critical {n : Nat} {cnf : CNF n} (S : Finset (Clause n))
    (hS : ∀ c ∈ S, CriticalClause cnf c) (π : TreeResProof cnf) : S.card ≤ π.tree.leaves := by
  have hsub : S ⊆ (leafClauses π.tree).toFinset := fun c hc =>
    List.mem_toFinset.mpr (critical_mem_leafClauses (hS c hc) π)
  calc S.card ≤ (leafClauses π.tree).toFinset.card := Finset.card_le_card hsub
    _ ≤ (leafClauses π.tree).length := List.toFinset_card_le _
    _ = π.tree.leaves := leafClauses_length _

/-- Selector variable `(i, j)` (row `i < k`, choice `j < m`) as variable `i * m + j`. -/
def selVar (k m : Nat) (i : Fin k) (j : Fin m) : Fin (k * m) :=
  ⟨i.val * m + j.val, by
    have h1 : (i.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m i.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := j.isLt
    omega⟩

/-- `selVar` is injective in the row and the choice. -/
theorem selVar_inj {k m : Nat} {i i' : Fin k} {j j' : Fin m}
    (h : selVar k m i j = selVar k m i' j') : i = i' ∧ j = j' := by
  have hv : i.val * m + j.val = i'.val * m + j'.val := congrArg Fin.val h
  have key : ∀ {a a' b b' : Nat}, b < m → b' < m → a < a' → a * m + b < a' * m + b' := by
    intro a a' b b' hb _ ha
    have h1 : (a + 1) * m ≤ a' * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt ha)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hi : i.val = i'.val := by
    rcases Nat.lt_trichotomy i.val i'.val with hlt | heq | hgt
    · exact absurd hv (Nat.ne_of_lt (key j.isLt j'.isLt hlt))
    · exact heq
    · exact absurd hv (Nat.ne_of_gt (key j'.isLt j.isLt hgt))
  refine ⟨Fin.ext hi, Fin.ext ?_⟩
  rw [hi] at hv
  omega

/-- Row clause `i`: some selector of row `i` is true. -/
def selRow (k m : Nat) (i : Fin k) : Clause (k * m) :=
  (List.finRange m).map (fun j => ⟨selVar k m i j, true⟩)

/-- Blocking clause of the row-choice function `f`: not every row `i` selects `f i`. -/
def selTuple (k m : Nat) (f : Fin k → Fin m) : Clause (k * m) :=
  (List.finRange k).map (fun i => ⟨selVar k m i (f i), false⟩)

/-- Explicit list of all functions `Fin k → Fin m`. -/
def allFuns (m : Nat) : (k : Nat) → List (Fin k → Fin m)
  | 0 => [Fin.elim0]
  | k + 1 => (allFuns m k).flatMap (fun f => (List.finRange m).map (fun j => (Fin.cons j f : Fin (k + 1) → Fin m)))

/-- Every function `Fin k → Fin m` occurs in `allFuns m k`. -/
theorem mem_allFuns (m : Nat) : ∀ (k : Nat) (f : Fin k → Fin m), f ∈ allFuns m k
  | 0, f => by
      simp only [allFuns, List.mem_singleton]
      funext i
      exact i.elim0
  | k + 1, f => by
      simp only [allFuns, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨Fin.tail f, mem_allFuns m k _, f 0, Fin.cons_self_tail f⟩

/-- The selector formula: `k` row clauses of width `m` plus the `m ^ k` blocking clauses of all
row-choice functions. -/
def selectorCNF (k m : Nat) : CNF (k * m) :=
  (List.finRange k).map (selRow k m) ++ (allFuns m k).map (selTuple k m)

/-- The selector formula is unsatisfiable. -/
theorem selectorCNF_unsat (k m : Nat) : CNF.Unsatisfiable (selectorCNF k m) := by
  intro a
  cases hev : CNF.eval (selectorCNF k m) a with
  | false => rfl
  | true =>
      exfalso
      rw [CNF.eval_eq_true_iff] at hev
      have hrow : ∀ i : Fin k, ∃ j : Fin m, a (selVar k m i j) = true := by
        intro i
        have hc := hev (selRow k m i)
          (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
        rw [Clause.eval_eq_true_iff] at hc
        obtain ⟨l, hl, hle⟩ := hc
        simp only [selRow, List.mem_map, List.mem_finRange, true_and] at hl
        obtain ⟨j, rfl⟩ := hl
        exact ⟨j, by simpa [Lit.eval] using hle⟩
      choose f hf using hrow
      have hc := hev (selTuple k m f)
        (List.mem_append_right _ (List.mem_map.mpr ⟨f, mem_allFuns m k f, rfl⟩))
      rw [Clause.eval_eq_true_iff] at hc
      obtain ⟨l, hl, hle⟩ := hc
      simp only [selTuple, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      simp [Lit.eval, hf i] at hle

/-- The assignment that sets exactly the selectors chosen by `f`. -/
def tupleAssign (k m : Nat) (f : Fin k → Fin m) : Assignment (k * m) :=
  fun v => decide (∃ i : Fin k, selVar k m i (f i) = v)

/-- Every blocking clause of the selector formula is critical. -/
theorem selTuple_critical (k m : Nat) (f : Fin k → Fin m) :
    CriticalClause (selectorCNF k m) (selTuple k m f) := by
  refine ⟨tupleAssign k m f, fun d hd hne => ?_⟩
  rcases List.mem_append.mp hd with hrow | htup
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    rw [Clause.eval_eq_true_iff]
    refine ⟨⟨selVar k m i (f i), true⟩, List.mem_map.mpr ⟨f i, List.mem_finRange _, rfl⟩, ?_⟩
    have hex : ∃ i' : Fin k, selVar k m i' (f i') = selVar k m i (f i) := ⟨i, rfl⟩
    simp [Lit.eval, tupleAssign, hex]
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp htup
    have hfg : g ≠ f := fun h => hne (h ▸ rfl)
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ f i := by
      by_contra hc
      exact hfg (funext fun i => by
        by_contra hne'
        exact hc ⟨i, hne'⟩)
    rw [Clause.eval_eq_true_iff]
    refine ⟨⟨selVar k m i (g i), false⟩, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ?_⟩
    have hnot : ¬ ∃ i' : Fin k, selVar k m i' (f i') = selVar k m i (g i) := by
      rintro ⟨i', h'⟩
      obtain ⟨rfl, h2⟩ := selVar_inj h'
      exact hi h2.symm
    simp [Lit.eval, tupleAssign, hnot]

/-- Distinct row-choice functions have distinct blocking clauses. -/
theorem selTuple_injective (k m : Nat) : Function.Injective (selTuple k m) := by
  intro f g h
  funext i
  have hmemf : (⟨selVar k m i (f i), false⟩ : Lit (k * m)) ∈ selTuple k m f :=
    List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩
  rw [h] at hmemf
  obtain ⟨i', _, hi'⟩ := List.mem_map.mp hmemf
  obtain ⟨rfl, hj⟩ := selVar_inj (congrArg Lit.var hi')
  exact hj.symm

/-- **`m ^ k` selector lower bound:** every tree-like resolution refutation of the selector
formula has at least `m ^ k` leaves, hence size `≥ m ^ k`. -/
theorem selectorCNF_treeRes_size_ge (k m : Nat) (π : TreeResProof (selectorCNF k m)) :
    m ^ k ≤ π.tree.size := by
  let S : Finset (Clause (k * m)) := Finset.univ.image (selTuple k m)
  have hS : S.card = m ^ k := by
    rw [Finset.card_image_of_injective _ (selTuple_injective k m), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h := card_le_leaves_of_critical S (fun c hc => by
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hc
    exact selTuple_critical k m f) π
  rw [hS] at h
  exact Nat.le_trans h (TreeResTree.leaves_le_size _)

/-! ## Section 5: Polynomial-Size `|F| ^ {Ω(k)}` Amplification -/

/-- **Polynomial-size super-polynomial amplification:** the blown-up pigeonhole formula
`bphpCNF k m` (`k + 1` pigeons, `k` holes, `m` colours) is unsatisfiable, has at most
`(k + 1) + (k + 1) ^ 2 · k · m ^ 2` clauses, and for `k, m ≥ 1` every tree-like refutation has size
`≥ m ^ ⌊k / 2⌋`. -/
theorem ar_amplification_poly_size_superpoly (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (AlekhnovichRazborovReductionCore.bphpCNF k m).length ≤
      (k + 1) + (k + 1) * ((k + 1) * (k * (m * m))) ∧
    CNF.Unsatisfiable (AlekhnovichRazborovReductionCore.bphpCNF k m) ∧
    ∀ t : TreeResProof (AlekhnovichRazborovReductionCore.bphpCNF k m), m ^ (k / 2) ≤ t.tree.size :=
  ⟨AlekhnovichRazborovReductionCore.bphpCNF_length_le k m,
    AlekhnovichRazborovReductionCore.bphpCNF_unsat k m,
    AlekhnovichRazborovReductionCore.bphpCNF_treeRes_size_ge_half k m hk hm⟩

/-! ## Section 6: Synthesis -/

/-- **Alekhnovich–Razborov parameterized transfer synthesis:**
1. `P ⊆ FPT ⊆ XP` for every parameterization;
2. polynomial automatability plus a polynomial gap reduction solves the promise problem in `P`;
3. polynomial automatability plus an Alekhnovich–Razborov gap reduction from
   `WeightedMonotoneCircuitSAT` gives `WeightedMonotoneCircuitSAT ∈ FPT`;
4. monotone circuits admit the exact-weight upgrade;
5. the selector formula is unsatisfiable and every tree-like refutation has size `≥ m ^ k`;
6. the polynomial-size blown-up pigeonhole formula forces tree-like size `≥ m ^ ⌊k / 2⌋`. -/
theorem alekhnovich_razborov_wp_transfer_synthesis :
    (∀ P : ParamLang, SATCertificate.InP P.lang → InFPT P) ∧
    (∀ P : ParamLang, InFPT P → InXP P) ∧
    (∀ (V : CookReckhowVerifier) (yes no : BWord → Prop),
      Automatable V → PolyGapReducible V yes no → PromiseInP yes no) ∧
    (∀ V : CookReckhowVerifier, Automatable V →
      PolyGapReducible V (fun x => wmcsatParamLang.lang x = true)
        (fun x => wmcsatParamLang.lang x = false) → InFPT wmcsatParamLang) ∧
    (∀ (n : Nat) (C : MonotoneCircuit n) (k : Nat), k ≤ n →
      (HasWeightLeSat C k ↔ ∃ α : Assignment n, weight α = k ∧ C.eval α = true)) ∧
    (∀ k m : Nat, CNF.Unsatisfiable (selectorCNF k m)) ∧
    (∀ (k m : Nat) (π : TreeResProof (selectorCNF k m)), m ^ k ≤ π.tree.size) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
      (AlekhnovichRazborovReductionCore.bphpCNF k m).length ≤
        (k + 1) + (k + 1) * ((k + 1) * (k * (m * m))) ∧
      CNF.Unsatisfiable (AlekhnovichRazborovReductionCore.bphpCNF k m) ∧
      ∀ t : TreeResProof (AlekhnovichRazborovReductionCore.bphpCNF k m),
        m ^ (k / 2) ≤ t.tree.size) :=
  ⟨fun _ h => inFPT_of_inP h, fun _ h => inXP_of_inFPT h,
    fun _ _ _ hA hR => automatable_polyGapReducible_promiseInP hA hR,
    fun V hA hR => automating_treeRes_poly_implies_wp_in_fpt V hA hR,
    fun _ C _ hk => hasWeightLeSat_iff_weight_eq C hk, selectorCNF_unsat,
    selectorCNF_treeRes_size_ge, ar_amplification_poly_size_superpoly⟩

end PNP.AlekhnovichRazborovWPHardness
