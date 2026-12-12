/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OptimalProofSystems
import PNP.ProofSystemsWithAdviceCore
import PNP.FK96InstanceAndKolmogorovModelCore
import PNP.Wrathall76OracleVsQuantifierTheorem
import PNP.BBS86SparseOracleAndLowHighCore

/-!
# Proof Systems Taking Proof-Length Advice and Sparse-`NP` Oracle Equivalence (`BKM09` Core 1)

Formalizes Sections 3–4 of Olaf Beyersdorff, Johannes Köbler, and Sebastian Müller, *"Proof Systems that Take Advice"*,
*Information and Computation* **209**(3):320–336, 2011 (`doi:10.1016/j.ic.2010.11.006`; *LATA 2009*, LNCS 5457,
pp. 164–175, `doi:10.1007/978-3-642-00982-2_14`; *SAT 2009*, LNCS 5584, pp. 65–72,
`doi:10.1007/978-3-642-02777-2_8`; *ECCC* `TR09-092`), importing `PNP.OptimalProofSystems` and
`PNP.ProofSystemsWithAdviceCore` directly: `Defs 1–2`, `PromiseP/k` & `PromiseNP/k`, length-injective pairing &
repaired `Prop 3` (`[BKM09-E1]`), `OracleProofSystem`, `[BKM09-E2]` guard, `Thm 4`, `Cor 5`, `Prop 5`, `Cors 6–7`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKM09AdviceAndSparseOracleProofCore

open PNP.OptimalProofSystems PNP.ProofSystemsWithAdvice PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge PNP.BogdanovTrevisanAMDerandCore
open PNP.SecondOrderBoundedArith PNP.SecondOrderPHHierarchy PNP.ClockedAlternationCookLevin
open PNP.FK96InstanceAndKolmogorovModelCore hiding Word

/-- Binary word type (`List Bool`), shared across `BinaryMachine` and `CorePolyTimeFn`. -/
abbrev Word := List Bool
/-- Classical Boolean decision wrapper avoiding `Decidable` synthesis issues on existential props. -/
noncomputable def classicalDecide (P : Prop) : Bool := @decide P (Classical.propDecidable P)
/-- `classicalDecide P = true` iff `P`. -/
@[simp] theorem classicalDecide_eq_true_iff (P : Prop) : classicalDecide P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)
/-- Composition of a `CorePolyTimeFn` Boolean predicate with a `CorePolyTimeFn` word map. -/
theorem core_comp_pred {R : Word → Bool} {g : Word → Word} (hR : CorePolyTimeFn (fun x => [R x]))
    (hg : CorePolyTimeFn g) : CorePolyTimeFn (fun x => [R (g x)]) := (core_comp hR hg).of_eq fun _ => rfl
/-- Monotonicity of polynomial bounds `c * (n + 1) ^ d ≤ C * (n + 1) ^ D` for `c ≤ C`, `d ≤ D`. -/
theorem poly_dom {a c d C D n : Nat} (ha : a ≤ c * (n + 1) ^ d) (hc : c ≤ C) (hd : d ≤ D) : a ≤ C * (n + 1) ^ D :=
  Nat.le_trans ha (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hd))
/-- Polynomial composition bound `b ≤ (c₂ * (c₁ + 2) ^ d₂) * (n + 1) ^ ((d₁ + 1) * d₂)`. -/
theorem poly_comp_bound {a b n c₁ d₁ c₂ d₂ : Nat} (h1 : a ≤ c₁ * (n + 1) ^ d₁) (h2 : b ≤ c₂ * (a + 1) ^ d₂) :
    b ≤ (c₂ * (c₁ + 2) ^ d₂) * (n + 1) ^ ((d₁ + 1) * d₂) := by
  have ha' : a ≤ c₁ * (n + 1) ^ (d₁ + 1) := poly_dom h1 (Nat.le_refl _) (by omega)
  have := Nat.one_le_pow (d₁ + 1) (n + 1) (Nat.succ_pos n)
  have hpow := Nat.pow_le_pow_left (show a + 1 ≤ (c₁ + 2) * (n + 1) ^ (d₁ + 1) by rw [Nat.add_mul]; nlinarith) d₂
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  exact Nat.le_trans h2 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c₂ hpow)
/-- Polynomial bound on `(pairWord u v).length` from polynomial bounds on `|u|` and `|v|`. -/
theorem pairWord_poly_bound {u v : Word} {c₁ d₁ c₂ d₂ n : Nat} (hu : u.length ≤ c₁ * (n + 1) ^ d₁)
    (hv : v.length ≤ c₂ * (n + 1) ^ d₂) : (pairWord u v).length ≤ (2 * c₁ + c₂ + 1) * (n + 1) ^ Nat.max d₁ d₂ := by
  have := poly_dom hu (Nat.le_refl _) (Nat.le_max_left d₁ d₂)
  have := poly_dom hv (Nat.le_refl _) (Nat.le_max_right d₁ d₂)
  have := Nat.one_le_pow (Nat.max d₁ d₂) (n + 1) (Nat.succ_pos n); rw [pairWord_length]; nlinarith
/-- Polynomial bound on `(encodeWordList ws).length` from count and element-length bounds. -/
theorem encodeWordList_poly_bound {ws : List Word} {cm dm cw dw n : Nat} (hm : ws.length ≤ cm * (n + 1) ^ dm)
    (hw : ∀ u ∈ ws, u.length ≤ cw * (n + 1) ^ dw) :
    (encodeWordList ws).length ≤ cm * (2 * cw + 2) * (n + 1) ^ (dm + dw) := by
  have hrec : ∀ xs : List Word, (∀ u ∈ xs, u.length ≤ cw * (n + 1) ^ dw) →
      (encodeWordList xs).length ≤ xs.length * ((2 * cw + 2) * (n + 1) ^ dw) := fun xs => by
    induction xs with
    | nil => intro _; simp [encodeWordList]
    | cons u us ih =>
      intro hall; have := hall u List.mem_cons_self; have := ih (fun v hv => hall v (List.mem_cons_of_mem _ hv))
      have := Nat.one_le_pow dw (n + 1) (Nat.succ_pos n)
      simp only [encodeWordList, pairWord_length, List.length_cons, Nat.succ_mul]; nlinarith
  calc (encodeWordList ws).length ≤ ws.length * ((2 * cw + 2) * (n + 1) ^ dw) := hrec ws hw
    _ ≤ (cm * (n + 1) ^ dm) * ((2 * cw + 2) * (n + 1) ^ dw) := Nat.mul_le_mul_right _ hm
    _ = cm * (2 * cw + 2) * (n + 1) ^ (dm + dw) := by rw [Nat.pow_add]; ring
/-- Dominate `c * (n + 1) ^ k` by `(n + 2) ^ (c + k)`. -/
theorem coeff_pow_le_plus_two (c k n : Nat) : c * (n + 1) ^ k ≤ (n + 2) ^ (c + k) := by
  have hc : c ≤ (n + 2) ^ c := by
    induction c with | zero => simp | succ c ih =>
      rw [Nat.pow_succ]; have := Nat.one_le_pow c (n + 2) (by omega); nlinarith
  calc c * (n + 1) ^ k ≤ (n + 2) ^ c * (n + 2) ^ k := Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) k)
    _ = (n + 2) ^ (c + k) := (Nat.pow_add ..).symm
/-- Equality `(l.drop i).headD b = l.getD i false` when `i < l.length`. -/
theorem drop_headD_eq_getD {l : List Bool} {i : Nat} (b : Bool) (hi : i < l.length) :
    (l.drop i).headD b = l.getD i false := by
  rw [List.drop_eq_getElem_cons hi, List.headD_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
/-- Duplicate-freeness of `ConstructiveKarpLipton.wordsUpTo B`. -/
theorem wordsUpTo_nodup (B : Nat) : (ConstructiveKarpLipton.wordsUpTo B).Nodup := by
  induction B with | zero => exact ConstructiveKarpLipton.wordsOfLen_nodup 0 | succ B ih =>
    refine List.nodup_append.mpr ⟨ih, ConstructiveKarpLipton.wordsOfLen_nodup (B + 1), fun x hx y hy hxy => ?_⟩
    subst hxy; have := (ConstructiveKarpLipton.mem_wordsUpTo_iff B x).mp hx
    have := (ConstructiveKarpLipton.mem_wordsOfLen_iff (B + 1) x).mp hy; omega

/-! ## Section 1: Partial Clocked Transducers, `Defs 1–2`, and `PromiseP/k` & `PromiseNP/k` -/
/-- Partial word transducer computable in deterministic polynomial time on a `BinaryMachine`. -/
def BMPartialPolyTimeFn (F : Word → Option Word) : Prop := BMPolyTimeFn (fun z => encodeOptWord (F z))
/-- Bidirectional `CorePolyTimeFn` characterization of `BMPartialPolyTimeFn`. -/
theorem bmPartialPolyTimeFn_iff_core (F : Word → Option Word) :
    BMPartialPolyTimeFn F ↔ CorePolyTimeFn (fun z => encodeOptWord (F z)) := (corePolyTimeFn_iff_bmPolyTimeFn _).symm
/-- Explicit polynomial output-length bound `c * (|z| + 1)^d` for any `BMPartialPolyTimeFn`. -/
theorem bmPartialPolyTimeFn_output_len_le {F : Word → Option Word} (hF : BMPartialPolyTimeFn F) :
    ∃ c d : Nat, ∀ z x : Word, F z = some x → x.length ≤ c * (z.length + 1) ^ d := by
  rcases (bmPartialPolyTimeFn_iff_core F).mp hF with ⟨w⟩
  exact ⟨w.coeff, w.deg, fun z x hx => by
    have h := w.toPolyWitness.len_le z; rw [hx] at h; simp [encodeOptWord] at h; omega⟩
/-- Any total `BMPolyTimeFn` lifts to `BMPartialPolyTimeFn` via `some`. -/
theorem bmPartialPolyTimeFn_some {f : Word → Word} (hf : BMPolyTimeFn f) :
    BMPartialPolyTimeFn (fun z => some (f z)) :=
  (bmPartialPolyTimeFn_iff_core _).mpr (core_consBit_of ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf) true)
/-- Conditional guard of a `BMPartialPolyTimeFn` by an `InBM_P` predicate. -/
theorem bmPartialPolyTimeFn_guard {P : Word → Bool} {F : Word → Option Word}
    (hP : InBM_P P) (hF : BMPartialPolyTimeFn F) : BMPartialPolyTimeFn (fun z => if P z then F z else none) :=
  (bmPartialPolyTimeFn_iff_core _).mpr ((core_iteBool ((inBM_P_iff_corePolyTimeFn P).mp hP)
    ((bmPartialPolyTimeFn_iff_core F).mp hF) (core_const [])).of_eq fun z => by
      cases hPz : P z <;> simp [hPz, encodeOptWord])
/-- Precomposition of a `BMPartialPolyTimeFn` with a total `BMPolyTimeFn`. -/
theorem bmPartialPolyTimeFn_comp {F : Word → Option Word} {g : Word → Word}
    (hF : BMPartialPolyTimeFn F) (hg : BMPolyTimeFn g) : BMPartialPolyTimeFn (fun z => F (g z)) :=
  (bmPartialPolyTimeFn_iff_core _).mpr
    (core_comp ((bmPartialPolyTimeFn_iff_core F).mp hF) ((corePolyTimeFn_iff_bmPolyTimeFn g).mpr hg))
/-- **BKM09 Definition 1 (`SemanticProofSystem`):** Partial surjective proof system `f : Σ* ⇀ L`. -/
structure SemanticProofSystem (L : Word → Bool) where
  eval : Word → Option Word
  sound : ∀ π x : Word, eval π = some x → L x = true
  complete : ∀ x : Word, L x = true → ∃ π : Word, eval π = some x
/-- Upper bound `t(|x|)` on minimal proof length in a `SemanticProofSystem` (`Definition 1`). -/
def SemanticProofSystem.tBounded {L : Word → Bool} (f : SemanticProofSystem L) (t : Nat → Nat) : Prop :=
  ∀ x : Word, L x = true → ∃ π : Word, π.length ≤ t x.length ∧ f.eval π = some x
/-- Polynomial proof-size boundedness of a `SemanticProofSystem` (`Definition 1`). -/
def SemanticProofSystem.IsPolyBounded {L : Word → Bool} (f : SemanticProofSystem L) : Prop :=
  ∃ c d : Nat, f.tBounded (fun n => c * (n + 1) ^ d)
/-- Proof-length simulation `f ≤ g` (`psSimulates g f`, `Definition 1`). -/
def psSimulates {L : Word → Bool} (g f : SemanticProofSystem L) : Prop :=
  ∃ c d : Nat, ∀ π x : Word, f.eval π = some x →
    ∃ π' : Word, π'.length ≤ c * (π.length + 1) ^ d ∧ g.eval π' = some x
/-- Polynomial-time simulation `f ≤_p g` (`psPSimulates g f`, `Definition 1`). -/
def psPSimulates {L : Word → Bool} (g f : SemanticProofSystem L) : Prop :=
  ∃ tr : Word → Word, BMPolyTimeFn tr ∧ ∀ π x : Word, f.eval π = some x → g.eval (tr π) = some x
/-- Mutual polynomial-time `p`-equivalence (`f ≤_p g ∧ g ≤_p f`). -/
def psPEquiv {L : Word → Bool} (f g : SemanticProofSystem L) : Prop := psPSimulates g f ∧ psPSimulates f g
/-- Every `p`-simulation (`psPSimulates g f`) induces a polynomial simulation (`psSimulates g f`). -/
theorem psPSimulates_imp_psSimulates {L : Word → Bool} {g f : SemanticProofSystem L}
    (h : psPSimulates g f) : psSimulates g f := by
  rcases h with ⟨tr, htr, hc⟩; rcases (corePolyTimeFn_iff_bmPolyTimeFn tr).mpr htr with ⟨w⟩
  exact ⟨w.coeff, w.deg, fun π x hx => ⟨tr π, w.toPolyWitness.len_le π, hc π x hx⟩⟩
/-- Transitivity of `psSimulates`. -/
theorem psSimulates_trans {L : Word → Bool} {h g f : SemanticProofSystem L}
    (h1 : psSimulates g f) (h2 : psSimulates h g) : psSimulates h f := by
  rcases h1 with ⟨c₁, d₁, hs₁⟩; rcases h2 with ⟨c₂, d₂, hs₂⟩
  exact ⟨c₂ * (c₁ + 2) ^ d₂, (d₁ + 1) * d₂, fun π x hx =>
    let ⟨pf₁, hl₁, he₁⟩ := hs₁ π x hx; let ⟨pf₂, hl₂, he₂⟩ := hs₂ pf₁ x he₁; ⟨pf₂, poly_comp_bound hl₁ hl₂, he₂⟩⟩
/-- Polynomial simulation preserves polynomial proof-size boundedness (`IsPolyBounded`). -/
theorem psSimulates_preserves_polyBounded {L : Word → Bool} {g f : SemanticProofSystem L}
    (hsim : psSimulates g f) (hf : f.IsPolyBounded) : g.IsPolyBounded := by
  rcases hsim with ⟨cs, ds, hs⟩; rcases hf with ⟨cf, df, hfb⟩
  exact ⟨cs * (cf + 2) ^ ds, (df + 1) * ds, fun x hx =>
    let ⟨π, hπl, hπe⟩ := hfb x hx; let ⟨π', hπ'l, hπ'e⟩ := hs π x hπe; ⟨π', poly_comp_bound hπl hπ'l, hπ'e⟩⟩
/-- **BKM09 Definition 2 (`SelectorAdvicePS` / `ps/k`):** Proof system for `L` taking `k` bits of
advice selected by a polynomial-time unary advice selector `sel : Σ* → 1*`. -/
structure SelectorAdvicePS (L : Word → Bool) (k : Nat → Nat) where
  trans : Word → Option Word
  trans_fp : BMPartialPolyTimeFn trans
  sel : Word → Word
  sel_fp : BMPolyTimeFn sel
  sel_unary : ∀ π : Word, (sel π).all (· == true) = true
  adv : Nat → Word
  adv_len : ∀ n : Nat, (adv n).length ≤ k n
  sound : ∀ π x : Word, trans (pairWord π (adv (sel π).length)) = some x → L x = true
  complete : ∀ x : Word, L x = true → ∃ π : Word, trans (pairWord π (adv (sel π).length)) = some x
/-- Evaluate a `SelectorAdvicePS` on proof `π`. -/
def SelectorAdvicePS.eval {L : Word → Bool} {k : Nat → Nat} (S : SelectorAdvicePS L k) (π : Word) :
    Option Word := S.trans (pairWord π (S.adv (S.sel π).length))
/-- Underlying `SemanticProofSystem` of a `SelectorAdvicePS`. -/
def SelectorAdvicePS.toSemantic {L : Word → Bool} {k : Nat → Nat} (S : SelectorAdvicePS L k) :
    SemanticProofSystem L := ⟨S.eval, S.sound, S.complete⟩
/-- **Proof-Length ("Input") Advice Proof System (`InputAdvicePS L k`, `pps/k`):**
`Definition 2` specialized to `ℓ(π) = 1^{|π|}` (advice depends strictly on proof length `|π|`). -/
structure InputAdvicePS (L : Word → Bool) (k : Nat → Nat) where
  trans : Word → Option Word
  trans_fp : BMPartialPolyTimeFn trans
  adv : Nat → Word
  adv_len : ∀ n : Nat, (adv n).length ≤ k n
  sound : ∀ π x : Word, trans (pairWord π (adv π.length)) = some x → L x = true
  complete : ∀ x : Word, L x = true → ∃ π : Word, trans (pairWord π (adv π.length)) = some x
/-- Evaluate an `InputAdvicePS` on proof `π`. -/
def InputAdvicePS.eval {L : Word → Bool} {k : Nat → Nat} (S : InputAdvicePS L k) (π : Word) :
    Option Word := S.trans (pairWord π (S.adv π.length))
/-- Underlying `SemanticProofSystem` of an `InputAdvicePS`. -/
def InputAdvicePS.toSemantic {L : Word → Bool} {k : Nat → Nat} (S : InputAdvicePS L k) :
    SemanticProofSystem L := ⟨S.eval, S.sound, S.complete⟩
/-- Embed an `InputAdvicePS L k` as a `SelectorAdvicePS L k` with `sel π = 1^{|π|}`. -/
def InputAdvicePS.toSelector {L : Word → Bool} {k : Nat → Nat} (S : InputAdvicePS L k) :
    SelectorAdvicePS L k where
  trans := S.trans; trans_fp := S.trans_fp; sel := fun π => List.replicate π.length true
  sel_fp := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_toUnary core_id)
  sel_unary := fun π => BBS86.all_true_replicate π.length; adv := S.adv; adv_len := S.adv_len
  sound := fun π x h => S.sound π x (by simpa [List.length_replicate] using h)
  complete := fun x hx => let ⟨π, hπ⟩ := S.complete x hx; ⟨π, by simpa [List.length_replicate] using hπ⟩
/-- `S.toSelector.eval` coincides pointwise with `S.eval`. -/
@[simp] theorem InputAdvicePS.toSelector_eval {L : Word → Bool} {k : Nat → Nat}
    (S : InputAdvicePS L k) (π : Word) : S.toSelector.eval π = S.eval π := by
  simp [SelectorAdvicePS.eval, InputAdvicePS.toSelector, InputAdvicePS.eval]
/-- Advice-free (`0`-bit) proof system for `L` (`ps/0`). -/
abbrev AdviceFreePS (L : Word → Bool) : Type := InputAdvicePS L (fun _ => 0)
/-- Logarithmic advice bound `c * (Nat.log2 (n + 2) + 1)` (strictly positive at `n = 0, 1`). -/
def kLogBound (c n : Nat) : Nat := c * (Nat.log2 (n + 2) + 1)
/-- Monotonicity of `kLogBound c` in `n`. -/
theorem kLogBound_mono (c : Nat) {m n : Nat} (h : m ≤ n) : kLogBound c m ≤ kLogBound c n :=
  Nat.mul_le_mul_left c (Nat.add_le_add_right (log2_mono (Nat.add_le_add_right h 2)) 1)
/-- Promise problem `(yes, no)` over `Word` with disjointness `yes ∩ no = ∅`. -/
structure PromiseProblem where
  yes : Word → Bool
  no : Word → Bool
  disjoint : ∀ x : Word, ¬(yes x = true ∧ no x = true)
/-- Non-uniform `PromiseP / k(n)`: separated by a deterministic `InPWithAdvice k` language. -/
def InPromisePWithAdvice (k : Nat → Nat) (P : PromiseProblem) : Prop :=
  ∃ L : Word → Bool, InPWithAdvice k L ∧
    (∀ x : Word, P.yes x = true → L x = true) ∧ (∀ x : Word, P.no x = true → L x = false)
/-- Non-uniform `PromiseNP / k(n)`: separated by an `InNPWithAdvice k` language. -/
def InPromiseNPWithAdvice (k : Nat → Nat) (P : PromiseProblem) : Prop :=
  ∃ L : Word → Bool, InNPWithAdvice k L ∧
    (∀ x : Word, P.yes x = true → L x = true) ∧ (∀ x : Word, P.no x = true → L x = false)
/-- Canonical proof-verification promise problem (`PromiseP/k` anchor) for `f : InputAdvicePS L k`. -/
def canonicalVerifyPromise {L : Word → Bool} {k : Nat → Nat} (f : InputAdvicePS L k) : PromiseProblem where
  yes := fun π => (f.eval π).isSome
  no := fun π => (f.eval π).isNone
  disjoint := fun π => by cases f.eval π <;> simp
/-- Canonical bounded-provability promise problem (`PromiseNP/k` anchor) for `f : InputAdvicePS L k`. -/
noncomputable def canonicalProvabilityPromise {L : Word → Bool} {k : Nat → Nat}
    (f : InputAdvicePS L k) : PromiseProblem where
  yes := fun z => classicalDecide (∃ π : Word, π.length = z.length ∧ f.eval π = some (fstWord z))
  no := fun z => !L (fstWord z)
  disjoint := fun z ⟨hy, hn⟩ => by
    obtain ⟨π, _, hev⟩ := (classicalDecide_eq_true_iff _).mp hy; rw [f.sound π (fstWord z) hev] at hn; cases hn
/-- **Canonical `PromiseP/k` and `PromiseNP/k` Characterization of Proof-Length Advice Systems.** -/
theorem bkm09_canonical_promiseP_and_promiseNP_characterization
    {L : Word → Bool} {k : Nat → Nat} (f : InputAdvicePS L k) :
    InPromisePWithAdvice k (canonicalVerifyPromise f) ∧ InPromiseNPWithAdvice k (canonicalProvabilityPromise f) := by
  constructor
  · have hV : InBM_P (fun z => !(encodeOptWord (f.trans z)).isEmpty) := (inBM_P_iff_corePolyTimeFn _).mpr
      (core_notBool (core_isNil_of ((bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp)))
    refine ⟨fun π => (f.eval π).isSome, ⟨_, f.adv, hV, f.adv_len, fun π => ?_⟩, fun _ h => h,
      fun π h => by cases hev : f.eval π <;> simp [canonicalVerifyPromise, hev] at h ⊢⟩
    dsimp only [InputAdvicePS.eval]; cases f.trans (pairWord π (f.adv π.length)) <;> rfl
  · let V : Word → Bool := fun u => decide ((sndWord u).length = (fstWord (fstWord u)).length) &&
      (encodeOptWord (f.trans (pairWord (sndWord u) (sndWord (fstWord u)))) ==
        encodeOptWord (some (fstWord (fstWord (fstWord u)))))
    have hV : InBM_P V := (inBM_P_iff_corePolyTimeFn _).mpr
      ((core_andBool (core_lenEq core_snd (core_fst_of core_fst))
        (core_eq (core_comp ((bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp)
          (core_pair core_snd (core_snd_of core_fst)))
          (core_consBit_of (core_fst_of (core_fst_of core_fst)) true))).of_eq fun _ => rfl)
    refine ⟨(canonicalProvabilityPromise f).yes, ⟨V, 1, 1, f.adv, hV, f.adv_len, fun z => ?_⟩, fun _ h => h,
      fun z h => Bool.eq_false_iff.mpr fun hy => (canonicalProvabilityPromise f).disjoint z ⟨hy, h⟩⟩
    simp only [canonicalProvabilityPromise, classicalDecide_eq_true_iff, Nat.one_mul, Nat.pow_one,
      V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun ⟨π, hl, he⟩ =>
        ⟨π, by omega, hl, by unfold InputAdvicePS.eval at he; rw [← hl]; exact congrArg _ he⟩,
      fun ⟨π, _, hl, he⟩ => ⟨π, hl, encodeOptWord_inj (by unfold InputAdvicePS.eval; rwa [hl])⟩⟩

/-! ## Section 2: Length-Injective Pairing (`cantorPair` / `sqPair`) and Repaired `Prop 3` (`[BKM09-E1]`) -/
/-- Cantor diagonal pairing `(n₁, n₂) ↦ (n₁ + n₂)(n₁ + n₂ + 1) / 2 + n₂` on `Nat × Nat`. -/
def cantorPair (n₁ n₂ : Nat) : Nat := (n₁ + n₂) * (n₁ + n₂ + 1) / 2 + n₂
/-- Length-injective polynomial pairing `sqPair n₁ n₂ := (n₁ + n₂ + 1) ^ 2 + n₂` on `Nat × Nat`. -/
def sqPair (n₁ n₂ : Nat) : Nat := (n₁ + n₂ + 1) ^ 2 + n₂
/-- Additive lower bound `n₁ + n₂ ≤ sqPair n₁ n₂`. -/
theorem add_le_sqPair (n₁ n₂ : Nat) : n₁ + n₂ ≤ sqPair n₁ n₂ := by
  dsimp only [sqPair]; rw [Nat.pow_two]; nlinarith
private def sqRootStep (w acc : Word) : Word := if (acc.length + 2) ^ 2 ≤ w.length then true :: acc else acc
private def sqRootPredUnary (w : Word) : Word := w.foldl (fun acc _ => sqRootStep w acc) []
private theorem sqRootPredUnary_eq {w : Word} {s : Nat} (hlo : (s + 1) ^ 2 ≤ w.length)
    (hhi : w.length < (s + 2) ^ 2) : sqRootPredUnary w = List.replicate s true := by
  have hfold : ∀ (xs : Word) (k : Nat), k ≤ s →
      xs.foldl (fun acc _ => sqRootStep w acc) (List.replicate k true) =
        List.replicate (Nat.min s (k + xs.length)) true := fun xs => by
    induction xs with
    | nil => intro k hk; simp [Nat.min_eq_right hk]
    | cons _ tl ih =>
      intro k hk; rw [List.foldl_cons]
      by_cases hlt : k < s
      · have h1 := Nat.le_trans (Nat.pow_le_pow_left (show k + 2 ≤ s + 1 by omega) 2) hlo
        have hst : sqRootStep w (List.replicate k true) = List.replicate (k + 1) true := by
          simp only [sqRootStep, List.length_replicate, h1, ↓reduceIte, List.replicate_succ]
        rw [hst]; simpa [Nat.add_assoc, Nat.add_comm 1 tl.length] using ih (k + 1) hlt
      · have heq : k = s := by omega
        have hst : sqRootStep w (List.replicate s true) = List.replicate s true := by
          simp only [sqRootStep, List.length_replicate, show ¬(s + 2) ^ 2 ≤ w.length by omega, ↓reduceIte]
        rw [heq, hst]; simpa [Nat.min_eq_left (Nat.le_add_right s _)] using ih s (Nat.le_refl s)
  have hs_le : s ≤ w.length := by rw [Nat.pow_two] at hlo; nlinarith
  simpa [sqRootPredUnary, Nat.min_eq_left hs_le] using hfold w 0 (Nat.zero_le s)
private theorem core_sqRootPredUnary : CorePolyTimeFn sqRootPredUnary := by
  let st : Bool → Word → Word → Word := fun _ acc w => sqRootStep w acc
  have hst : CorePolyTimeFn (fun p => st ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_lenLe (BogdanovTrevisanAMDerandCore.core_polyUnary 1 2
        (core_consBit_of (core_fst_of core_snd) true)) (core_snd_of core_snd))
      (core_consBit_of (core_fst_of core_snd) true) (core_fst_of core_snd)).of_eq fun _ => by
        simp [st, sqRootStep, Nat.one_mul, List.length_replicate, Nat.add_assoc]
  exact (core_loopBits_bounded core_id (core_const []) hst (fun w acc => acc.length ≤ w.length) 1 1
    (fun _ => Nat.zero_le _) (fun w _ acc hl => by
      refine ⟨by simp [Nat.pow_one]; omega, ?_⟩; dsimp only [st, sqRootStep]
      split_ifs with h
      · simp only [List.length_cons]; rw [Nat.pow_two] at h; nlinarith
      · exact hl)).of_eq fun _ => rfl
/-- Inverse of `sqPair` on `Nat`: recovers `(n₁, n₂)` from `sqPair n₁ n₂`. -/
def sqUnpair (n : Nat) : Nat × Nat :=
  let s := (sqRootPredUnary (List.replicate n true)).length; let n₂ := n - (s + 1) ^ 2; (s - n₂, n₂)
/-- `sqUnpair` is a left inverse to `sqPair`. -/
@[simp] theorem sqUnpair_sqPair (n₁ n₂ : Nat) : sqUnpair (sqPair n₁ n₂) = (n₁, n₂) := by
  have hlo : (n₁ + n₂ + 1) ^ 2 ≤ (List.replicate (sqPair n₁ n₂) true).length := by simp [sqPair]
  have hhi : (List.replicate (sqPair n₁ n₂) true).length < (n₁ + n₂ + 2) ^ 2 := by
    simp only [List.length_replicate, sqPair, Nat.pow_two]; nlinarith
  dsimp only [sqUnpair]; rw [sqRootPredUnary_eq hlo hhi, List.length_replicate]; simp only [sqPair]; ext <;> omega
/-- Component bound `(sqUnpair n).2 ≤ n`. -/
theorem sqUnpair_snd_le (n : Nat) : (sqUnpair n).2 ≤ n := Nat.sub_le _ _
/-- Unary `sqUnpair` mapping `w` to `pairWord 1^{n₁} 1^{n₂}` with `(n₁, n₂) = sqUnpair |w|`. -/
def sqUnpairUnary (w : Word) : Word :=
  let sU := sqRootPredUnary w; let u₂ := w.drop ((sU.length + 1) ^ 2)
  pairWord (sU.drop u₂.length) (List.replicate u₂.length true)
/-- Exact specification of `sqUnpairUnary`. -/
theorem sqUnpairUnary_eq (w : Word) :
    sqUnpairUnary w =
      pairWord (List.replicate (sqUnpair w.length).1 true) (List.replicate (sqUnpair w.length).2 true) := by
  have hfold : ∀ (xs ys acc : Word), xs.length = ys.length →
      xs.foldl (fun a _ => sqRootStep w a) acc =
        ys.foldl (fun a _ => sqRootStep (List.replicate w.length true) a) acc := fun xs => by
    induction xs with
    | nil => intro ys acc h; cases ys <;> simp at h ⊢
    | cons _ tl ih => intro ys acc h; cases ys with | nil => simp at h | cons _ tl' =>
      rw [List.foldl_cons, List.foldl_cons, show sqRootStep w acc = sqRootStep (List.replicate w.length true) acc by
        simp [sqRootStep, List.length_replicate]]; exact ih tl' _ (Nat.succ.inj h)
  have hall : ∀ (xs acc : Word), acc.all (· == true) = true →
      (xs.foldl (fun a _ => sqRootStep w a) acc).all (· == true) = true := fun xs => by
    induction xs with | nil => exact fun _ h => h | cons _ tl ih =>
      intro acc h; rw [List.foldl_cons]; exact ih _ (by
        unfold sqRootStep; split_ifs; · simp only [List.all_cons, beq_self_eq_true, Bool.true_and]; exact h
        · exact h)
  have hs_eq : sqRootPredUnary w = sqRootPredUnary (List.replicate w.length true) := hfold w _ [] (by simp)
  have hsU_rep : sqRootPredUnary w = List.replicate (sqRootPredUnary w).length true :=
    BBS86.eq_replicate_true_of_all_true (hall w [] rfl)
  dsimp only [sqUnpairUnary, sqUnpair]
  rw [← hs_eq, List.length_drop, hsU_rep, List.drop_replicate, List.length_replicate]
/-- `sqUnpairUnary` lies in `CorePolyTimeFn`. -/
theorem core_sqUnpairUnary : CorePolyTimeFn sqUnpairUnary := by
  have hu₂ := core_drop core_id (BogdanovTrevisanAMDerandCore.core_polyUnary 1 2 core_sqRootPredUnary)
  exact (core_pair (core_drop core_sqRootPredUnary hu₂) (core_toUnary hu₂)).of_eq fun _ => by
    simp [sqUnpairUnary, Nat.one_mul, List.length_replicate]
/-- Unary `sqPair` mapping `pairWord u₁ u₂` to `1^{sqPair |u₁| |u₂|}`. -/
def sqPairUnary (z : Word) : Word :=
  List.replicate (1 * ((fstWord z ++ sndWord z).length + 1) ^ 2) true ++ List.replicate (sndWord z).length true
/-- Exact specification of `sqPairUnary`. -/
theorem sqPairUnary_eq (z : Word) :
    sqPairUnary z = List.replicate (sqPair (fstWord z).length (sndWord z).length) true := by
  simp [sqPairUnary, sqPair, ← List.replicate_add]
/-- `sqPairUnary` lies in `CorePolyTimeFn`. -/
theorem core_sqPairUnary : CorePolyTimeFn sqPairUnary :=
  (core_append (BogdanovTrevisanAMDerandCore.core_polyUnary 1 2 (core_append core_fst core_snd))
    (core_toUnary core_snd)).of_eq fun _ => rfl
/-- **`[BKM09-E1]` Manuscript Erratum Refutation (`Proposition 3` Monotonicity & Empty Language):**
At `k m = m`, `n₁ = 3, n₂ = 9, cantorPair 3 9 = 87`, `|h(9)| = 9 > 3 = k(n₁)` refutes `k(n₁)` while
`k(n₂) = 9 ≤ 87 = k(87)` holds; and `L = ∅` has no `x₀ ∈ L` yet admits a partial `InputAdvicePS`. -/
theorem bkm09_e1_prop3_monotonicity_and_empty_lang_refutation :
    (cantorPair 3 9 = 87 ∧ (∀ m : Nat, (List.replicate m true).length ≤ m) ∧
      ¬((List.replicate 9 true).length ≤ (fun m => m) 3) ∧
      (List.replicate 9 true).length ≤ (fun m => m) (cantorPair 3 9)) ∧
    ((¬∃ x₀ : Word, (fun _ : Word => false) x₀ = true) ∧
      Nonempty (InputAdvicePS (fun _ : Word => false) (fun _ => 0))) :=
  ⟨⟨by decide, fun _ => by simp, by decide, by decide⟩,
    ⟨fun ⟨_, h⟩ => Bool.noConfusion h,
      ⟨{ trans := fun _ => none, trans_fp := (bmPartialPolyTimeFn_iff_core _).mpr (core_const [])
         adv := fun _ => [], adv_len := fun _ => Nat.le_refl 0
         sound := fun _ _ h => (nomatch h), complete := fun _ h => (nomatch h) }⟩⟩⟩
/-- **Repaired BKM09 Proposition 3 (`bkm09_prop3_selector_to_input_advice_pequiv`, `[BKM09-E1]`):**
For every monotone `k`, every `L`, and every `f : SelectorAdvicePS L k`, there exists `f' : InputAdvicePS L k`
(`adv' n = f.adv (sqUnpair n).2`, bounded by `k(n₂) ≤ k(n)`) with `psPEquiv f.toSemantic f'.toSemantic`. -/
theorem bkm09_prop3_selector_to_input_advice_pequiv
    {k : Nat → Nat} (hmono : ∀ {m n : Nat}, m ≤ n → k m ≤ k n) {L : Word → Bool} (f : SelectorAdvicePS L k) :
    ∃ f' : InputAdvicePS L k, psPEquiv f.toSemantic f'.toSemantic := by
  let trans' : Word → Option Word := fun z =>
    let π' := fstWord z; let u12 := sqUnpairUnary π'; let π := π'.take (fstWord u12).length
    if decide ((f.sel π).length = (sndWord u12).length) then f.trans (pairWord π (sndWord z)) else none
  let adv' : Nat → Word := fun n => f.adv (sqUnpair n).2
  let padFwd : Word → Word := fun π =>
    π ++ (sqPairUnary (pairWord (List.replicate π.length true) (f.sel π))).drop π.length
  have hpad_len : ∀ π : Word, (padFwd π).length = sqPair π.length (f.sel π).length := fun π => by
    dsimp only [padFwd]; rw [List.length_append, List.length_drop, sqPairUnary_eq]
    simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
    have := Nat.le_trans (Nat.le_add_right π.length (f.sel π).length) (add_le_sqPair _ _); omega
  have hf'_pad : ∀ π : Word, trans' (pairWord (padFwd π) (adv' (padFwd π).length)) = f.eval π := fun π => by
    dsimp only [trans', adv', SelectorAdvicePS.eval, padFwd]
    simp only [fstWord_pairWord, sndWord_pairWord, sqUnpairUnary_eq, show ∀ π : Word, (π ++ (sqPairUnary
      (pairWord (List.replicate π.length true) (f.sel π))).drop π.length).length = sqPair π.length (f.sel π).length
      from hpad_len, sqUnpair_sqPair, List.length_replicate, List.take_left, decide_true, ↓reduceIte]
  let f' : InputAdvicePS L k :=
    { trans := trans'
      trans_fp := by
        have hu12 := core_comp core_sqUnpairUnary core_fst; have hπ := core_take core_fst (core_fst_of hu12)
        have hsel := core_comp ((corePolyTimeFn_iff_bmPolyTimeFn f.sel).mpr f.sel_fp) hπ
        exact bmPartialPolyTimeFn_guard ((inBM_P_iff_corePolyTimeFn _).mpr (core_lenEq hsel (core_snd_of hu12)))
          ((bmPartialPolyTimeFn_iff_core _).mpr
            (core_comp ((bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp) (core_pair hπ core_snd)))
      adv := adv', adv_len := fun n => Nat.le_trans (f.adv_len (sqUnpair n).2) (hmono (sqUnpair_snd_le n))
      sound := fun π' x h => by
        dsimp only [trans', adv'] at h; simp only [fstWord_pairWord, sndWord_pairWord, sqUnpairUnary_eq,
          List.length_replicate, decide_eq_true_eq] at h; split_ifs at h with hl; rw [← hl] at h; exact f.sound _ x h
      complete := fun x hx => let ⟨π, hπ⟩ := f.complete x hx; ⟨padFwd π, by rw [hf'_pad]; exact hπ⟩ }
  refine ⟨f',
    ⟨padFwd, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_append core_id (core_drop (core_comp core_sqPairUnary
      (core_pair (core_toUnary core_id) ((corePolyTimeFn_iff_bmPolyTimeFn f.sel).mpr f.sel_fp))) core_id)),
      fun π x hx => by change trans' (pairWord (padFwd π) (adv' (padFwd π).length)) = _; rw [hf'_pad]; exact hx⟩,
    ⟨fun π' => π'.take (fstWord (sqUnpairUnary π')).length,
      (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_take core_id (core_fst_of core_sqUnpairUnary)),
      fun π' x hx => by
        change f'.eval π' = some x at hx; unfold InputAdvicePS.eval at hx
        dsimp only [f', trans', adv', SelectorAdvicePS.toSemantic, SelectorAdvicePS.eval] at hx ⊢
        simp only [fstWord_pairWord, sndWord_pairWord, sqUnpairUnary_eq, List.length_replicate,
          decide_eq_true_eq] at hx ⊢; split_ifs at hx with hl; rwa [hl]⟩⟩

/-! ## Section 3: Sparse-`NP` Oracles, `[BKM09-E2]`, `Theorem 4`, `Cor 5`, `Prop 5`, `Cors 6–7` -/
/-- **Adaptive Polynomial-Time Oracle Proof System (`OracleProofSystem A L` / `PS^A`).** -/
structure OracleProofSystem (A : Word → Bool) (L : Word → Bool) where
  budget : Word → Word
  budget_fp : BMPolyTimeFn budget
  nextQuery : Word → Word
  nextQuery_fp : BMPolyTimeFn nextQuery
  outFn : Word → Option Word
  outFn_fp : BMPartialPolyTimeFn outFn
  sound : ∀ π x : Word, outFn (pairWord π (runAdaptiveOracle nextQuery A π (budget π).length)) = some x → L x = true
  complete : ∀ x : Word, L x = true → ∃ π : Word,
    outFn (pairWord π (runAdaptiveOracle nextQuery A π (budget π).length)) = some x
/-- Evaluate an `OracleProofSystem A L` on proof `π`. -/
def OracleProofSystem.eval {A L : Word → Bool} (G : OracleProofSystem A L) (π : Word) : Option Word :=
  G.outFn (pairWord π (runAdaptiveOracle G.nextQuery A π (G.budget π).length))
/-- Underlying `SemanticProofSystem` of an `OracleProofSystem`. -/
def OracleProofSystem.toSemantic {A L : Word → Bool} (G : OracleProofSystem A L) :
    SemanticProofSystem L := ⟨G.eval, G.sound, G.complete⟩
/-- Lockstep compatibility bridge with `Wrathall76OracleVsQuantifierTheorem.oracleHistory`. -/
theorem wrathall_oracleHistory_eq_runAdaptiveOracle
    (M : Wrathall76OracleVsQuantifierTheorem.PolyTimeOracleMachine) (A : Word → Bool) (x : Word) (m : Nat) :
    Wrathall76OracleVsQuantifierTheorem.oracleHistory M A x m =
      runAdaptiveOracle (fun p => M.queryFn.run
        (Wrathall76AlternatingQuantifierCore.pairWord (fstWord p) (sndWord p))) A x m := by
  induction m with
  | zero => rfl
  | succ i ih => simp [Wrathall76OracleVsQuantifierTheorem.oracleHistory, runAdaptiveOracle, ih]
/-- Unguarded census-certificate check from `Theorem 4(2)`, omitting `a.length ≤ B` (`[BKM09-E2]`). -/
def unguardedCensusCheck (VA : Word → Word → Bool) (m : Nat) (entries : List (Word × Word)) : Bool :=
  decide (entries.length = m) && decide (entries.map Prod.fst).Nodup && entries.all (fun p => VA p.1 p.2)
/-- Repaired `[BKM09-E2]` guarded census-certificate check enforcing `a.length ≤ B` on every entry. -/
def guardedCensusCheck (VA : Word → Word → Bool) (B m : Nat) (entries : List (Word × Word)) : Bool :=
  unguardedCensusCheck VA m entries && entries.all (fun p => decide (p.1.length ≤ B))
/-- **`[BKM09-E2]` Concrete Unsoundness Counterexample Theorem (`Theorem 4(2)` Omitted Guard):**
At `A = {"0", "1111"}`, `B = p(2) = 3`, census `1`, `a₁ = "1111"` passes `unguardedCensusCheck`,
hides `"0" ∈ A`, and yields `"00"` (`unSatWord [false, false] = false`); `guardedCensusCheck` rejects. -/
theorem bkm09_e2_thm4_unguarded_length_unsound :
    let A : Word → Bool := fun w => (w == [false]) || (w == [true, true, true, true])
    let VA : Word → Word → Bool := fun a _ => A a
    let spoof : List (Word × Word) := [([true, true, true, true], [])]
    BBS86.censusUpTo A 3 = 1 ∧ unguardedCensusCheck VA (BBS86.censusUpTo A 3) spoof = true ∧
    decide ([false] ∈ spoof.map Prod.fst) ≠ A [false] ∧ unSatWord [false, false] = false ∧
    guardedCensusCheck VA 3 (BBS86.censusUpTo A 3) spoof = false := by decide
/-- Nodup-subset length inequality `l₁.length ≤ l₂.length` when `l₁.Nodup` and `l₁ ⊆ l₂`. -/
theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd; obtain ⟨u, v, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
    have hsub' : ∀ x ∈ t, x ∈ u ++ v := fun x hx => by
      have hx2 := hsub x (List.mem_cons_of_mem _ hx); simp only [List.mem_append, List.mem_cons] at hx2 ⊢
      rcases hx2 with h1 | rfl | h2 <;> [exact Or.inl h1; exact absurd hx hnd.1; exact Or.inr h2]
    have hle := ih hnd.2 hsub'; simp only [List.length_cons, List.length_append] at hle ⊢; omega
/-- Set equality `x ∈ l₁ ↔ x ∈ l₂` whenever `l₁.Nodup`, `l₁ ⊆ l₂`, and `l₂.length ≤ l₁.length`. -/
theorem list_mem_iff_of_nodup_subset_eq_len {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) (hlen : l₂.length ≤ l₁.length) : ∀ x : α, x ∈ l₁ ↔ x ∈ l₂ := fun x =>
  ⟨fun hx => hsub x hx, fun hx => by
    by_contra hnot
    have hle := list_nodup_length_le_of_subset (List.nodup_cons.mpr ⟨hnot, hnd₁⟩)
      (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact hx; exact hsub y hy'])
    simp only [List.length_cons] at hle; omega⟩
/-- **Repaired `[BKM09-E2]` Guarded Census Set-Equality Lemma (`bkm09_guarded_census_set_eq`).** -/
theorem bkm09_guarded_census_set_eq {A : Word → Bool} {VA : Word → Word → Bool}
    (hVA_sound : ∀ a w : Word, VA a w = true → A a = true) {B : Nat} {entries : List (Word × Word)}
    (hchk : guardedCensusCheck VA B (BBS86.censusUpTo A B) entries = true) :
    ∀ q : Word, q.length ≤ B → decide (q ∈ entries.map Prod.fst) = A q := by
  simp only [guardedCensusCheck, unguardedCensusCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hlen, hnd⟩, hvalid⟩, hcap⟩
  let trueSet : List Word := (ConstructiveKarpLipton.wordsUpTo B).filter A
  have hiff := list_mem_iff_of_nodup_subset_eq_len (l₂ := trueSet) hnd (fun a ha => by
      obtain ⟨⟨a', w⟩, hm, rfl⟩ := List.mem_map.mp ha
      exact List.mem_filter.mpr
        ⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff B a').mpr (hcap _ hm), hVA_sound a' w (hvalid _ hm)⟩)
    (by simp [trueSet, List.length_map, hlen, BBS86.censusUpTo])
  intro q hq; apply Bool.eq_iff_iff.mpr
  simp [decide_eq_true_eq, hiff q, trueSet, ConstructiveKarpLipton.mem_wordsUpTo_iff, hq]
/-- Surjective polynomial-time word decoder `1^i ↦ ((natToBinMin i).reverse.tail).reverse`. -/
def decodeIdxWord (u : Word) : Word := ((natToBinMin u.length).reverse.tail).reverse
/-- `decodeIdxWord` lies in `CorePolyTimeFn`. -/
theorem core_decodeIdxWord : CorePolyTimeFn decodeIdxWord :=
  (core_comp core_reverse_word (core_comp core_tailW (core_comp core_reverse_word core_lenToBin))).of_eq fun _ => rfl
/-- Exact upper bound `wordToNat w < 2 ^ |w|`. -/
theorem wordToNat_lt_two_pow : ∀ w : Word, wordToNat w < 2 ^ w.length
  | [] => by decide
  | b :: tl => by have := wordToNat_lt_two_pow tl; cases b <;> (simp [wordToNat, Nat.pow_succ]; omega)
/-- Every word `a` of length `≤ B` appears as `decodeIdxWord (1^i)` for some `i < 2 ^ (B + 1)`. -/
theorem exists_idx_decodeIdxWord {B : Nat} {a : Word} (ha : a.length ≤ B) :
    ∃ i : Nat, i < 2 ^ (B + 1) ∧ decodeIdxWord (List.replicate i true) = a := by
  let i := wordToNat (a ++ [true])
  have hi : i < 2 ^ (B + 1) := Nat.lt_of_lt_of_le (by simpa using wordToNat_lt_two_pow (a ++ [true]))
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right ha 1))
  have hbin : natToBinMin i = a ++ [true] :=
    ((stripTrailingFalse_eq_natToBinMin_iff (a ++ [true]) i).mpr rfl).symm.trans
      (by simp [stripTrailingFalse, dropLeadingFalse])
  exact ⟨i, hi, by simp [decodeIdxWord, hbin]⟩
/-- Unary logarithmic bound generator `1^{c * |(natToBinMin (|u| + 2))|}`. -/
def kLogWord : Nat → Word → Word
  | 0, _ => [] | c + 1, u => List.replicate (natToBinMin (u.length + 2)).length true ++ kLogWord c u
/-- Exact length of `kLogWord c u`. -/
@[simp] theorem kLogWord_length (c : Nat) (u : Word) :
    (kLogWord c u).length = c * (natToBinMin (u.length + 2)).length := by
  induction c with | zero => simp [kLogWord] | succ c ih => simp [kLogWord, ih, Nat.succ_mul, Nat.add_comm]
/-- `kLogWord c` lies in `CorePolyTimeFn`. -/
theorem core_kLogWord (c : Nat) : CorePolyTimeFn (kLogWord c) := by
  induction c with | zero => exact core_const [] | succ c ih =>
    exact (core_append (core_toUnary
      (core_comp core_lenToBin (core_consBit_of (core_consBit_of core_id true) true))) ih).of_eq fun _ => rfl
/-- Sandwich `kLogBound c |u| ≤ |(kLogWord c u)| ≤ kLogBound (2 * c) |u|`. -/
theorem kLogWord_length_sandwich (c : Nat) (u : Word) :
    kLogBound c u.length ≤ (kLogWord c u).length ∧ (kLogWord c u).length ≤ kLogBound (2 * c) u.length := by
  rw [kLogWord_length]
  have hlo : Nat.log2 (u.length + 2) + 1 ≤ (natToBinMin (u.length + 2)).length := by
    have h2 : u.length + 2 < 2 ^ (natToBinMin (u.length + 2)).length := by
      have := wordToNat_lt_two_pow (natToBinMin (u.length + 2)); rwa [wordToNat_natToBinMin] at this
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (Nat.lt_of_le_of_lt (two_pow_log2_le (m := u.length + 2) (by omega)) h2); omega
  have hhi : (natToBinMin (u.length + 2)).length ≤ 2 * (Nat.log2 (u.length + 2) + 1) := by
    have h1 := natToBinMin_length_le_log2 (u.length + 2)
    have h4 : 2 * (u.length + 2) < 2 ^ (Nat.log2 (u.length + 2) + 2) := by
      have := lt_two_pow_log2_succ (u.length + 2); rw [Nat.pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (Nat.lt_of_le_of_lt (Nat.le_trans (two_pow_log2_le (m := u.length + 2 + 1) (by omega)) (by omega)) h4); omega
  exact ⟨Nat.mul_le_mul_left c hlo, by dsimp only [kLogBound]; nlinarith⟩
private theorem two_pow_kLogBound_le_poly (k n : Nat) : 2 ^ (kLogBound k n + 1) ≤ 2 * 4 ^ k * (n + 1) ^ k := by
  dsimp only [kLogBound]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, Nat.mul_comm k _, Nat.pow_mul]
  have h1 : 2 ^ (Nat.log2 (n + 2) + 1) ≤ 4 * (n + 1) := by
    have := two_pow_log2_le (m := n + 2) (by omega); rw [Nat.pow_succ]; omega
  have hpow := Nat.pow_le_pow_left h1 k; rw [Nat.mul_pow] at hpow; nlinarith
/-- Lookup row `i` in `encodeWordList ws` returns `ws[i]` for `i < ws.length`. -/
theorem lookupBMRowW_encodeWordList {ws : List Word} {i : Nat} (hi : i < ws.length) :
    lookupBMRowW (List.replicate i true) (encodeWordList ws) = ws[i] := by
  have hfold : ∀ (q : Nat) (xs : List Word),
      (List.replicate q true).foldl (fun rem _ => sndWord rem) (encodeWordList xs) = encodeWordList (xs.drop q) := by
    intro q; induction q with | zero => intro xs; simp | succ q ih =>
      intro xs; rw [List.replicate_succ, List.foldl_cons]
      cases xs with
      | nil => simpa [encodeWordList, show sndWord ([] : Word) = [] from rfl] using ih []
      | cons u us => simpa [encodeWordList] using ih us
  dsimp only [lookupBMRowW]; rw [hfold, List.drop_eq_getElem_cons hi]; simp [encodeWordList]
/-- Polynomial query-length and cumulative-census bounds for a sparse oracle proof system. -/
theorem sparse_query_and_census_poly {A L : Word → Bool}
    (cs ds : Nat) (hcs : ∀ n, BBS86.censusAt A n ≤ cs * n ^ ds + cs) (G : OracleProofSystem A L) :
    ∃ Cp Dp Cc Dc : Nat,
      (∀ pf h : Word, h.length ≤ (G.budget pf).length →
        (G.nextQuery (pairWord pf h)).length ≤ Cp * (pf.length + 1) ^ Dp) ∧
      (∀ n : Nat, BBS86.censusUpTo A (Cp * (n + 1) ^ Dp) ≤ Cc * (n + 1) ^ Dc) := by
  rcases (corePolyTimeFn_iff_bmPolyTimeFn G.budget).mpr G.budget_fp with ⟨wb⟩
  rcases (corePolyTimeFn_iff_bmPolyTimeFn G.nextQuery).mpr G.nextQuery_fp with ⟨wq⟩
  let Cp := wq.coeff * (2 * 1 + wb.coeff + 1 + 2) ^ wq.deg; let Dp := (Nat.max 1 wb.deg + 1) * wq.deg
  let Dc := (Dp + 1) + (Dp + 1) * ds; let Cc := (Cp + 2) * (2 * cs + 1) * (Cp + 2) ^ ds
  refine ⟨Cp, Dp, Cc, Dc, fun pf h hh => poly_comp_bound (pairWord_poly_bound
      (by simp : pf.length ≤ 1 * (pf.length + 1) ^ 1) (Nat.le_trans hh (wb.toPolyWitness.len_le pf)))
      (wq.toPolyWitness.len_le _), fun n => ?_⟩
  have hcens : ∀ B : Nat, BBS86.censusUpTo A B ≤ (B + 1) * (cs * (B + 1) ^ ds + cs) := fun B => by
    induction B with
    | zero =>
      have := hcs 0; have := Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (Nat.zero_le 1) ds)
      rw [show BBS86.censusUpTo A 0 = BBS86.censusAt A 0 by simp [BBS86.censusUpTo, BBS86.censusAt,
        BBS86.sliceWords, ConstructiveKarpLipton.wordsUpTo, ConstructiveKarpLipton.wordsOfLen]]
      simp only [Nat.zero_add, Nat.one_mul]; omega
    | succ B ih =>
      have := hcs (B + 1); have hmon := Nat.add_le_add_right
        (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (show B + 1 ≤ B + 2 by omega) ds)) cs
      rw [show BBS86.censusUpTo A (B + 1) = BBS86.censusUpTo A B + BBS86.censusAt A (B + 1) by simp [BBS86.censusUpTo,
        BBS86.censusAt, BBS86.sliceWords, ConstructiveKarpLipton.wordsUpTo, List.filter_append],
        show B + 1 + 1 = B + 2 by omega, Nat.succ_mul]
      have := Nat.le_trans ih (Nat.mul_le_mul_left (B + 1) hmon); omega
  let pB := Cp * (n + 1) ^ Dp
  have hp1 : pB + 1 ≤ (Cp + 2) * (n + 1) ^ (Dp + 1) := by
    have : pB ≤ Cp * (n + 1) ^ (Dp + 1) := poly_dom (Nat.le_refl pB) (Nat.le_refl _) (by omega)
    have := Nat.one_le_pow (Dp + 1) (n + 1) (Nat.succ_pos n); rw [Nat.add_mul]; nlinarith
  have hds : cs * (pB + 1) ^ ds + cs ≤ (2 * cs + 1) * (pB + 1) ^ ds := by
    have := Nat.one_le_pow ds (pB + 1) (Nat.succ_pos _); nlinarith
  have hpow := Nat.pow_le_pow_left hp1 ds; rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc BBS86.censusUpTo A pB ≤ (pB + 1) * (cs * (pB + 1) ^ ds + cs) := hcens pB
    _ ≤ ((Cp + 2) * (n + 1) ^ (Dp + 1)) * ((2 * cs + 1) * ((Cp + 2) ^ ds * (n + 1) ^ ((Dp + 1) * ds))) :=
        Nat.mul_le_mul hp1 (Nat.le_trans hds (Nat.mul_le_mul_left _ hpow))
    _ = Cc * (n + 1) ^ Dc := by dsimp only [Cc, Dc]; rw [Nat.pow_add]; ring
/-- Adaptive oracle transcript verifier against a finite encoded lookup table `ent`. -/
def checkOracleHist (budget nextQuery keyFn : Word → Word) (pf hist mU ent : Word) : Bool :=
  decide (hist.length = (budget pf).length) && (List.range hist.length).all (fun t => ((hist.drop t).headD false) ==
    (List.range mU.length).any (fun i =>
      keyFn (lookupBMRowW (List.replicate i true) ent) == nextQuery (pairWord pf (hist.take t))))
/-- `checkOracleHist` belongs to `CorePolyTimeFn`. -/
theorem core_checkOracleHist {budget nextQuery keyFn pfF histF mUF entF : Word → Word}
    (hbud : CorePolyTimeFn budget) (hnq : CorePolyTimeFn nextQuery) (hkey : CorePolyTimeFn keyFn)
    (hpf : CorePolyTimeFn pfF) (hhist : CorePolyTimeFn histF) (hmU : CorePolyTimeFn mUF) (hent : CorePolyTimeFn entF) :
    CorePolyTimeFn (fun z => [checkOracleHist budget nextQuery keyFn (pfF z) (histF z) (mUF z) (entF z)]) := by
  let Pmem : Word → Nat → Bool := fun q1 i => keyFn (lookupBMRowW (List.replicate i true) (entF (fstWord q1))) ==
    nextQuery (pairWord (pfF (fstWord q1)) ((histF (fstWord q1)).take (sndWord q1).length))
  have hmem : CorePolyTimeFn (fun q2 => [Pmem (fstWord q2) (sndWord q2).length]) := by
    have hq1 := core_fst; have hui := core_snd; have hz1 := core_fst_of hq1; have hut := core_snd_of hq1
    exact (core_eq (core_comp hkey (core_comp core_lookupBMRowW_pub
        (core_pair (core_toUnary hui) (core_comp hent hz1))))
      (core_comp hnq (core_pair (core_comp hpf hz1) (core_take (core_comp hhist hz1) hut)))).of_eq fun _ => by
        simp only [Pmem, fstWord_pairWord, sndWord_pairWord]
  let Pstep : Word → Nat → Bool := fun z t => (((histF z).drop t).headD false) ==
    (List.range (mUF z).length).any (fun i =>
      keyFn (lookupBMRowW (List.replicate i true) (entF z)) == nextQuery (pairWord (pfF z) ((histF z).take t)))
  have hstep : CorePolyTimeFn (fun q1 => [Pstep (fstWord q1) (sndWord q1).length]) :=
    (core_eq (core_headBool (core_drop (core_comp hhist core_fst) core_snd))
      (core_boundedAny (P := Pmem) (core_comp hmU core_fst) hmem)).of_eq fun q1 => by
        dsimp only [Pstep, Pmem]; cases ((histF (fstWord q1)).drop (sndWord q1).length).headD false <;>
        cases ((List.range (mUF (fstWord q1)).length).any fun m =>
          keyFn (lookupBMRowW (List.replicate m true) (entF (fstWord q1))) ==
            nextQuery (pairWord (pfF (fstWord q1)) ((histF (fstWord q1)).take (sndWord q1).length))) <;> rfl
  exact (core_andBool (core_lenEq hhist (core_comp hbud hpf))
    (core_boundedAll (P := Pstep) hhist hstep)).of_eq fun _ => rfl
/-- Soundness of `checkOracleHist`: valid table-checked transcript equals `runAdaptiveOracle`. -/
theorem checkOracleHist_sound (B : Word → Bool) {budget nextQuery keyFn : Word → Word}
    {Bnd : Nat} {pf hist mU ent : Word}
    (hq_le : ∀ h : Word, h.length ≤ (budget pf).length → (nextQuery (pairWord pf h)).length ≤ Bnd)
    (hset : ∀ q : Word, q.length ≤ Bnd →
      ((List.range mU.length).any (fun i => keyFn (lookupBMRowW (List.replicate i true) ent) == q)) = B q)
    (hchk : checkOracleHist budget nextQuery keyFn pf hist mU ent = true) :
    hist = runAdaptiveOracle nextQuery B pf (budget pf).length := by
  simp only [checkOracleHist, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  refine (eq_runAdaptiveOracle_iff nextQuery B pf hist _).mpr ⟨hchk.1, fun t ht => ?_⟩
  have ht' : t < hist.length := by rwa [hchk.1]
  rw [← drop_headD_eq_getD false ht', hchk.2 t ht']
  exact hset _ (hq_le _ (by rw [List.length_take, hchk.1]; exact Nat.min_le_right _ _))
/-- Completeness of `checkOracleHist` for exact encoded oracle slices `ws`. -/
theorem checkOracleHist_complete (B : Word → Bool) {budget nextQuery keyFn : Word → Word} {Bnd : Nat} {pf : Word}
    {ws : List Word} (hq_le : ∀ h : Word, h.length ≤ (budget pf).length → (nextQuery (pairWord pf h)).length ≤ Bnd)
    (hws : ∀ q : Word, q.length ≤ Bnd → (B q = true ↔ ∃ u ∈ ws, keyFn u = q)) :
    checkOracleHist budget nextQuery keyFn pf (runAdaptiveOracle nextQuery B pf (budget pf).length)
      (List.replicate ws.length true) (encodeWordList ws) = true := by
  simp only [checkOracleHist, runAdaptiveOracle_length, List.length_replicate, decide_true, Bool.true_and,
    List.all_eq_true, List.mem_range, beq_iff_eq]; intro t ht
  have hhist := (eq_runAdaptiveOracle_iff nextQuery B pf _ (budget pf).length).mp rfl
  rw [drop_headD_eq_getD false (by simpa [runAdaptiveOracle_length] using ht), hhist.2 t ht]
  have htake : ((runAdaptiveOracle nextQuery B pf (budget pf).length).take t).length ≤ (budget pf).length := by
    rw [List.length_take, runAdaptiveOracle_length]; exact Nat.min_le_right _ _
  apply Bool.eq_iff_iff.mpr; rw [hws _ (hq_le _ htake)]; simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨fun ⟨u, hu, hku⟩ => let ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hu
      ⟨i, hi, by rw [lookupBMRowW_encodeWordList hi, hgi, hku]⟩,
    fun ⟨i, hi, hku⟩ => ⟨ws[i], List.getElem_mem hi, by rwa [lookupBMRowW_encodeWordList hi] at hku⟩⟩

/-- **Repaired BKM09 Theorem 4(1) (`bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle`):**
Every logarithmic-advice proof system `f : SelectorAdvicePS L (kLogBound c)` for `L ∈ coNP`
(`InBM_PiP 1 L`) is simulated by an advice-free `OracleProofSystem A L` with `A ∈ SPARSE ∩ NP`. -/
theorem bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle
    {L : Word → Bool} (hcoNP : InBM_PiP 1 L) {c : Nat} (f : SelectorAdvicePS L (kLogBound c)) :
    ∃ (A : Word → Bool) (G : OracleProofSystem A L),
      BBS86.IsSparse A ∧ InBM_SigmaP 1 A ∧ SATCertificate.InNP A ∧ psSimulates G.toSemantic f.toSemantic := by
  obtain ⟨f', hf_peq⟩ := bkm09_prop3_selector_to_input_advice_pequiv (fun h => kLogBound_mono c h) f
  have hnotL : InBM_SigmaP 1 (fun x => !L x) := (inBM_PiP_compl_iff_inBM_SigmaP 1 _).mp
    (by simpa [show (fun x => !(!L x)) = L from funext fun x => Bool.not_not (L x)] using hcoNP)
  rcases hnotL with ⟨degsL, R_notL, hR_notL, hspec_notL⟩
  let dL := degsL 0; obtain ⟨ctr, dtr, htr_len⟩ := bmPartialPolyTimeFn_output_len_le f'.trans_fp
  let A : Word → Bool := fun z =>
    classicalDecide (isPairWord z = true ∧ fstWord z = List.replicate (fstWord z).length true ∧
      (sndWord z).length ≤ (kLogWord c (fstWord z)).length ∧
      ∃ pf : Word, pf.length = (fstWord z).length ∧
        ∃ ψ : Word, f'.trans (pairWord pf (sndWord z)) = some ψ ∧ L ψ = false)
  have hSparse : BBS86.IsSparse A := by
    let C0 := 2 * 4 ^ (2 * c); refine ⟨C0 * 2 ^ (2 * c + 1), 2 * c + 1, fun m => ?_⟩
    let cand : List Word := (List.range (m + 1)).flatMap fun n =>
      (ConstructiveKarpLipton.wordsUpTo (kLogBound (2 * c) m)).map (pairWord (List.replicate n true))
    have hle1 := list_nodup_length_le_of_subset (l₂ := cand) ((ConstructiveKarpLipton.wordsOfLen_nodup m).filter A)
      fun z hz => by
        simp only [BBS86.sliceWords, List.mem_filter, ConstructiveKarpLipton.mem_wordsOfLen_iff,
          A, classicalDecide_eq_true_iff] at hz; rcases hz with ⟨hlz, hpz, hun, hal, _⟩
        have hn_le : (fstWord z).length ≤ m := by rw [← hlz]; exact fstWord_length_le z
        simp only [cand, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨(fstWord z).length, by omega, sndWord z, (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr
            (Nat.le_trans hal (Nat.le_trans (kLogWord_length_sandwich c _).2 (kLogBound_mono (2 * c) hn_le))),
          by rw [← hun]; exact beq_iff_eq.mp hpz⟩
    have hconst : ∀ l : List Nat, (l.flatMap fun n =>
        (ConstructiveKarpLipton.wordsUpTo (kLogBound (2 * c) m)).map (pairWord (List.replicate n true))).length =
        l.length * (ConstructiveKarpLipton.wordsUpTo (kLogBound (2 * c) m)).length := fun l => by
      induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    have hwu : (ConstructiveKarpLipton.wordsUpTo (kLogBound (2 * c) m)).length ≤ C0 * (m + 1) ^ (2 * c) := by
      rw [wordsUpTo_length_eq]; exact Nat.le_trans (Nat.sub_le _ 1) (two_pow_kLogBound_le_poly (2 * c) m)
    have htot : cand.length ≤ C0 * (m + 1) ^ (2 * c + 1) := by
      simp only [cand, hconst, List.length_range, Nat.pow_succ]
      calc (m + 1) * _ ≤ (m + 1) * (C0 * (m + 1) ^ (2 * c)) := Nat.mul_le_mul_left _ hwu
        _ = C0 * ((m + 1) ^ (2 * c) * (m + 1)) := by ring
    have hbin : (m + 1) ^ (2 * c + 1) ≤ 2 ^ (2 * c + 1) * m ^ (2 * c + 1) + 1 := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hp := Nat.pow_le_pow_left (show m + 1 ≤ 2 * m by omega) (2 * c + 1); rw [Nat.mul_pow] at hp; omega
    have hmul := Nat.mul_le_mul_left C0 hbin; rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hmul
    have := Nat.le_mul_of_pos_right C0 (Nat.one_le_pow (2 * c + 1) 2 (by omega))
    exact Nat.le_trans hle1 (Nat.le_trans htot (Nat.le_trans hmul (by omega)))
  have hNPA : InBM_SigmaP 1 A := by
    let cu := (ctr + 3) ^ dL; let ku := (dtr + 1) * dL; let dA := (2 + cu + 1) + (ku + 1)
    let RA : Word → Bool := fun q =>
      let z := fstWord q; let w := sndWord q; let pf := fstWord w; let u := sndWord w
      let trOut := encodeOptWord (f'.trans (pairWord pf (sndWord z)))
      isPairWord z && (fstWord z == List.replicate (fstWord z).length true) &&
        decide ((sndWord z).length ≤ (kLogWord c (fstWord z)).length) && decide (pf.length = (fstWord z).length) &&
        !(trOut.isEmpty) && decide (u.length ≤ (trOut.tail.length + 2) ^ dL) && R_notL (pairWord trOut.tail u)
    have hRA : InBM_P RA := by
      rw [inBM_P_iff_corePolyTimeFn]
      have hz := core_fst; have hw := core_snd; have hpf := core_fst_of hw; have hu := core_snd_of hw
      have htr := core_comp ((bmPartialPolyTimeFn_iff_core f'.trans).mp f'.trans_fp) (core_pair hpf (core_snd_of hz))
      have hψ := core_tailW_of htr
      exact (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_andBool
        (core_eq (core_pair (core_fst_of hz) (core_snd_of hz)) hz)
        (core_eq (core_fst_of hz) (core_toUnary (core_fst_of hz))))
        (core_lenLe (core_snd_of hz) (core_comp (core_kLogWord c) (core_fst_of hz))))
        (core_lenEq hpf (core_fst_of hz))) (core_notBool (core_isNil_of htr)))
        (core_lenLe hu (core_polyPlusTwoUnary hψ dL)))
        (core_comp_pred ((inBM_P_iff_corePolyTimeFn R_notL).mp hR_notL) (core_pair hψ hu))).of_eq fun _ => by
          simp only [RA, isPairWord, Bool.and_assoc, List.length_replicate, fstWord_pairWord, sndWord_pairWord]
    refine ⟨fun _ => dA, RA, hRA, fun z => ?_⟩
    show A z = true ↔ ∃ w : Word, w.length ≤ (z.length + 2) ^ dA ∧ RA (pairWord z w) = true
    simp only [A, RA, classicalDecide_eq_true_iff, decide_eq_true_eq, fstWord_pairWord,
      sndWord_pairWord, Bool.and_eq_true, isPairWord, beq_iff_eq]
    constructor
    · rintro ⟨hpz, hun, hal, pf, hpfl, ψ, htr, hLf⟩
      obtain ⟨u, hul, hRu⟩ := (hspec_notL ψ).mp (by simp [hLf]); dsimp only [altQuantSat] at hRu
      have hpz_l : (pairWord pf (sndWord z)).length = z.length := by rw [pairWord_length, hpfl, ← pairWord_length, hpz]
      have hψ1 : ψ.length ≤ ctr * (z.length + 1) ^ (dtr + 1) :=
        poly_dom (by simpa [hpz_l] using htr_len _ ψ htr) (Nat.le_refl _) (by omega)
      have hul' : u.length ≤ cu * (z.length + 1) ^ ku := by
        have := Nat.one_le_pow (dtr + 1) (z.length + 1) (Nat.succ_pos _)
        have hs : ψ.length + 2 ≤ (ctr + 3) * (z.length + 1) ^ (dtr + 1) := by rw [Nat.add_mul]; nlinarith
        have hp := Nat.pow_le_pow_left hs dL; rw [Nat.mul_pow, ← Nat.pow_mul] at hp; exact Nat.le_trans hul hp
      have hpf_p : pf.length ≤ 1 * (z.length + 1) ^ 1 := by have := fstWord_length_le z; rw [hpfl]; simp; omega
      have hpw := poly_dom (pairWord_poly_bound hpf_p hul') (Nat.le_refl _)
        (Nat.max_le.mpr ⟨Nat.succ_pos ku, Nat.le_succ ku⟩)
      exact ⟨pairWord pf u, Nat.le_trans hpw (coeff_pow_le_plus_two (2 * 1 + cu + 1) (ku + 1) z.length),
        ⟨⟨⟨⟨⟨⟨hpz, hun⟩, hal⟩, by simp [hpfl]⟩, by simp [htr, encodeOptWord]⟩,
          by simpa [htr, encodeOptWord] using hul⟩, by simpa [htr, encodeOptWord] using hRu⟩⟩
    · rintro ⟨w, _, ⟨⟨⟨⟨⟨⟨hpz, hun⟩, hal⟩, hpfl⟩, hne⟩, hul⟩, hRu⟩⟩
      cases htr : f'.trans (pairWord (fstWord w) (sndWord z)) with
      | none => simp [htr, encodeOptWord] at hne
      | some ψ =>
        simp only [htr, encodeOptWord, List.tail_cons] at hul hRu
        have hnot : (!L ψ) = true := (hspec_notL ψ).mpr ⟨sndWord w, hul, hRu⟩
        refine ⟨hpz, hun, hal, fstWord w, hpfl, ψ, htr, ?_⟩; cases hL : L ψ <;> [rfl; simp [hL] at hnot]
  let Qcoeff := 2 * 4 ^ (2 * c)
  let budget : Word → Word := fun z => List.replicate (Qcoeff * ((fstWord z).length + 1) ^ (2 * c)) true
  let nextQuery : Word → Word := fun p =>
    pairWord (List.replicate (fstWord (fstWord p)).length true) (decodeIdxWord (sndWord p))
  let checkIdx : Word → Nat → Bool := fun p i =>
    let z := fstWord p; let hist := sndWord p; let pf := fstWord z; let φ := sndWord z
    let ai := decodeIdxWord (List.replicate i true)
    decide (i + 1 ≤ hist.length) && decide (ai.length ≤ (kLogWord c pf).length) &&
      !((hist.drop i).headD false) && (encodeOptWord (f'.trans (pairWord pf ai)) == encodeOptWord (some φ))
  let outFn : Word → Option Word := fun p =>
    if (List.range ((sndWord p).length + 1)).any (checkIdx p) then some (sndWord (fstWord p)) else none
  have hout_fp : BMPartialPolyTimeFn outFn := by
    have hchk : CorePolyTimeFn (fun q => [checkIdx (fstWord q) (sndWord q).length]) := by
      have hp := core_fst; have hui := core_snd; have hz := core_fst_of hp; have hhist := core_snd_of hp
      have hpf := core_fst_of hz; have hφ := core_snd_of hz
      have hai : CorePolyTimeFn (fun q => decodeIdxWord (List.replicate (sndWord q).length true)) :=
        (core_comp core_decodeIdxWord hui).of_eq fun _ => by simp [decodeIdxWord]
      have c1 : CorePolyTimeFn (fun q => [decide ((sndWord q).length + 1 ≤ (sndWord (fstWord q)).length)]) :=
        (core_lenLe (core_consBit_of hui true) hhist).of_eq fun _ => by simp [List.length_cons]
      have c4 := core_eq (core_comp ((bmPartialPolyTimeFn_iff_core f'.trans).mp f'.trans_fp)
        (core_pair hpf hai)) (core_consBit_of hφ true)
      exact (core_andBool (core_andBool (core_andBool c1 (core_lenLe hai (core_comp (core_kLogWord c) hpf)))
        (core_notBool (core_headBool (core_drop hhist hui)))) c4).of_eq fun _ => by
          simp only [checkIdx, fstWord_pairWord, sndWord_pairWord, encodeOptWord]
    exact bmPartialPolyTimeFn_guard ((inBM_P_iff_corePolyTimeFn _).mpr
      ((core_boundedAny (P := checkIdx) (core_consBit_of (core_toUnary core_snd) true) hchk).of_eq
        fun _ => by simp [List.length_replicate]))
      (bmPartialPolyTimeFn_some (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_fst))
  have hG_sound : ∀ z x : Word,
      outFn (pairWord z (runAdaptiveOracle nextQuery A z (budget z).length)) = some x → L x = true := fun z x hout => by
    let H := runAdaptiveOracle nextQuery A z (budget z).length
    change outFn (pairWord z H) = some x at hout
    dsimp only [outFn] at hout; simp only [fstWord_pairWord, sndWord_pairWord] at hout
    split_ifs at hout with hany; cases hout
    simp only [List.any_eq_true, List.mem_range, checkIdx, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hany
    obtain ⟨i, _, ⟨⟨hi_le, hai_l⟩, hbf⟩, htr_eq⟩ := hany; have htr := encodeOptWord_inj htr_eq
    have hi_lt : i < (budget z).length := by simpa [H, runAdaptiveOracle_length] using hi_le
    have hh := (eq_runAdaptiveOracle_iff nextQuery A z H (budget z).length).mp rfl
    rw [drop_headD_eq_getD false (by simpa [H, runAdaptiveOracle_length] using hi_lt), hh.2 i hi_lt] at hbf
    have hd : decodeIdxWord (H.take i) = decodeIdxWord (List.replicate i true) := by
      simp [decodeIdxWord, List.length_take, H, runAdaptiveOracle_length, Nat.min_eq_left (Nat.le_of_lt hi_lt)]
    simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, hd] at hbf; by_contra hnot
    have hAt : A (pairWord (List.replicate (fstWord z).length true)
        (decodeIdxWord (List.replicate i true))) = true := by
      dsimp only [A]; rw [classicalDecide_eq_true_iff]
      exact ⟨isPairWord_pairWord _ _, by simp,
        by simpa [fstWord_pairWord, sndWord_pairWord, kLogWord] using hai_l, fstWord z, by simp, sndWord z,
        by simpa [fstWord_pairWord, sndWord_pairWord] using htr, Bool.eq_false_iff.mpr hnot⟩
    rw [hAt] at hbf; cases hbf
  have hG_sim_f' : ∀ pf φ : Word, f'.eval pf = some φ →
      outFn (pairWord (pairWord pf φ)
        (runAdaptiveOracle nextQuery A (pairWord pf φ) (budget (pairWord pf φ)).length)) = some φ := fun pf φ hev => by
    let H := runAdaptiveOracle nextQuery A (pairWord pf φ) (budget (pairWord pf φ)).length
    let aStar := f'.adv pf.length; have ha_klog := Nat.le_trans (f'.adv_len pf.length) (kLogWord_length_sandwich c pf).1
    obtain ⟨i, hi_pow, hdec_i⟩ := exists_idx_decodeIdxWord (Nat.le_trans ha_klog (kLogWord_length_sandwich c pf).2)
    have hi_bud : i < (budget (pairWord pf φ)).length := by
      simpa [budget] using Nat.lt_of_lt_of_le hi_pow (two_pow_kLogBound_le_poly (2 * c) pf.length)
    have hAf : A (pairWord (List.replicate pf.length true) aStar) = false := by
      apply Bool.eq_false_iff.mpr; intro hAt; dsimp only [A] at hAt; rw [classicalDecide_eq_true_iff] at hAt
      rcases hAt with ⟨_, _, _, pf', hpfl', ψ, htr', hLf'⟩
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hpfl' htr'
      have hs := f'.sound pf' ψ (by dsimp only [aStar] at htr'; rwa [hpfl']); rw [hs] at hLf'; cases hLf'
    have hany_t : (List.range (H.length + 1)).any (checkIdx (pairWord (pairWord pf φ) H)) = true := by
      rw [List.any_eq_true]; refine ⟨i, by simp only [List.mem_range, H, runAdaptiveOracle_length]; omega, ?_⟩
      simp only [checkIdx, fstWord_pairWord, sndWord_pairWord, hdec_i,
        Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq]
      have hh := (eq_runAdaptiveOracle_iff nextQuery A (pairWord pf φ) H (budget (pairWord pf φ)).length).mp rfl
      rw [drop_headD_eq_getD false (by simpa [H, runAdaptiveOracle_length] using hi_bud), hh.2 i hi_bud]
      have hd : decodeIdxWord (H.take i) = aStar := by
        simpa [decodeIdxWord, List.length_take, H, runAdaptiveOracle_length, Nat.min_eq_left (Nat.le_of_lt hi_bud)]
          using hdec_i
      simp only [nextQuery, fstWord_pairWord, sndWord_pairWord, hd, hAf, H, runAdaptiveOracle_length]
      exact ⟨⟨⟨by omega, ha_klog⟩, trivial⟩, congrArg encodeOptWord hev⟩
    change outFn (pairWord (pairWord pf φ) H) = some φ
    dsimp only [outFn]; simp only [fstWord_pairWord, sndWord_pairWord, hany_t, ↓reduceIte]
  let G : OracleProofSystem A L :=
    { budget := budget
      budget_fp := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (BogdanovTrevisanAMDerandCore.core_polyUnary Qcoeff (2 * c) core_fst)
      nextQuery := nextQuery
      nextQuery_fp := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (core_pair (core_toUnary (core_fst_of core_fst)) (core_comp core_decodeIdxWord core_snd))
      outFn := outFn, outFn_fp := hout_fp, sound := hG_sound
      complete := fun x hx => let ⟨pf, hpf⟩ := f'.complete x hx; ⟨pairWord pf x, hG_sim_f' pf x hpf⟩ }
  have hsim_f' : psSimulates G.toSemantic f'.toSemantic := by
    let Cφ := ctr * (2 * 1 + 3 * c + 1 + 2) ^ dtr
    refine ⟨2 * 1 + Cφ + 1, Nat.max 1 ((1 + 1) * dtr), fun pf φ hev => ⟨pairWord pf φ, ?_, hG_sim_f' pf φ hev⟩⟩
    have ha_le : (f'.adv pf.length).length ≤ (3 * c) * (pf.length + 1) ^ 1 := by
      have h1 := f'.adv_len pf.length; dsimp only [kLogBound] at h1
      have := log2_le_self (pf.length + 2); rw [Nat.pow_one]
      have := Nat.mul_le_mul_left c (show Nat.log2 (pf.length + 2) + 1 ≤ 3 * (pf.length + 1) by omega); linarith
    have hpf_le : pf.length ≤ 1 * (pf.length + 1) ^ 1 := by simp
    exact pairWord_poly_bound hpf_le (poly_comp_bound (pairWord_poly_bound hpf_le ha_le) (htr_len _ φ hev))
  exact ⟨A, G, hSparse, hNPA, (inBM_SigmaP1_iff_inNP A).mp hNPA,
    psSimulates_trans (psPSimulates_imp_psSimulates hf_peq.1) hsim_f'⟩

/-- **Repaired BKM09 Theorem 4(2) (`bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log`, `[BKM09-E2]`):**
Every `OracleProofSystem A L` under a sparse `NP` oracle (`BBS86.IsSparse A ∧ InBM_SigmaP 1 A`) is
simulated by a logarithmic-advice proof system `f : InputAdvicePS L (kLogBound c)` enforcing the
repaired `[BKM09-E2]` witness-length guard `a_i.length ≤ p(|π_f|)`. -/
theorem bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log
    {A L : Word → Bool} (hSparse : BBS86.IsSparse A) (hNP : InBM_SigmaP 1 A) (G : OracleProofSystem A L) :
    ∃ (c : Nat) (f : InputAdvicePS L (kLogBound c)), psSimulates f.toSemantic G.toSemantic := by
  rcases hSparse with ⟨cs, ds, hcs⟩; rcases hNP with ⟨degsA, RA, hRA, hspecA⟩; let dA := degsA 0
  obtain ⟨Cp, Dp, Cc, Dc, hq_le, hcu_le⟩ := sparse_query_and_census_poly cs ds hcs G
  rcases (corePolyTimeFn_iff_bmPolyTimeFn G.budget).mpr G.budget_fp with ⟨wb⟩
  let pBound (n : Nat) : Nat := Cp * (n + 1) ^ Dp
  let cAdv := Nat.log2 (Cc + 2) + Dc + 4
  let adv : Nat → Word := fun n => natToBinMin (BBS86.censusUpTo A (pBound n))
  have hadv_len : ∀ n : Nat, (adv n).length ≤ kLogBound cAdv n := fun n => by
    have hcu : BBS86.censusUpTo A (pBound n) + 1 ≤ (Cc + 2) * (n + 1) ^ Dc := by
      have := hcu_le n; have := Nat.one_le_pow Dc (n + 1) (Nat.succ_pos _); nlinarith
    have hlt_pow : (Cc + 2) * (n + 1) ^ Dc < 2 ^ ((Nat.log2 (Cc + 2) + 1) + Dc * (Nat.log2 (n + 2) + 1)) := by
      have hB : (n + 1) ^ Dc ≤ 2 ^ (Dc * (Nat.log2 (n + 2) + 1)) := by
        rw [Nat.mul_comm, Nat.pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) (lt_two_pow_log2_succ (n + 2)))) Dc
      rw [Nat.pow_add]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hB)
        ((Nat.mul_lt_mul_right (Nat.pow_pos (by omega))).mpr (lt_two_pow_log2_succ (Cc + 2)))
    have hexp : Nat.log2 ((Cc + 2) * (n + 1) ^ Dc) < (Nat.log2 (Cc + 2) + 1) + Dc * (Nat.log2 (n + 2) + 1) :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt
        (two_pow_log2_le (by have := Nat.one_le_pow Dc (n + 1) (Nat.succ_pos _); nlinarith)) hlt_pow)
    have := natToBinMin_length_le_log2 (BBS86.censusUpTo A (pBound n)); have := log2_mono hcu
    dsimp only [adv, kLogBound, cAdv]; have := Nat.succ_pos (Nat.log2 (n + 2)); nlinarith
  let entryAt (ent : Word) (i : Nat) : Word := lookupBMRowW (List.replicate i true) ent
  let checkCerts : Word → Bool := fun z =>
    let πg := fstWord z; let pf := fstWord πg; let mU := fstWord (sndWord πg); let ent := sndWord (sndWord (sndWord πg))
    decide (mU.length = wordToNat (sndWord z)) &&
      (List.range mU.length).all (fun i =>
        let ew := entryAt ent i; let a := fstWord ew; let w := sndWord ew
        decide (a.length ≤ pBound pf.length) && decide (w.length ≤ (a.length + 2) ^ dA) && RA (pairWord a w) &&
          (List.range mU.length).all (fun j => decide (i = j) || !(a == fstWord (entryAt ent j))))
  let validAll : Word → Bool := fun z => let πg := fstWord z
    checkCerts z && checkOracleHist G.budget G.nextQuery fstWord (fstWord πg)
      (fstWord (sndWord (sndWord πg))) (fstWord (sndWord πg)) (sndWord (sndWord (sndWord πg)))
  have hvalid_inP : InBM_P validAll := by
    rw [inBM_P_iff_corePolyTimeFn]
    have hπg := core_fst; have hpf := core_fst_of hπg; have hmU := core_fst_of (core_snd_of hπg)
    have hhist := core_fst_of (core_snd_of (core_snd_of hπg)); have hent := core_snd_of (core_snd_of (core_snd_of hπg))
    let Pnd : Word → Nat → Bool := fun q1 j =>
      let ent := sndWord (sndWord (sndWord (fstWord (fstWord q1))))
      decide ((sndWord q1).length = j) || !(fstWord (entryAt ent (sndWord q1).length) == fstWord (entryAt ent j))
    have hnodup : CorePolyTimeFn (fun q2 => [Pnd (fstWord q2) (sndWord q2).length]) := by
      have hq1 := core_fst; have huj := core_snd; have hui := core_snd_of hq1
      have hent1 := core_snd_of (core_snd_of (core_snd_of (core_fst_of (core_fst_of hq1))))
      have hai := core_fst_of (core_comp core_lookupBMRowW_pub (core_pair (core_toUnary hui) hent1))
      have haj := core_fst_of (core_comp core_lookupBMRowW_pub (core_pair (core_toUnary huj) hent1))
      exact (core_orBool (core_lenEq hui huj) (core_notBool (core_eq hai haj))).of_eq fun _ => by
        simp only [Pnd, entryAt, fstWord_pairWord, sndWord_pairWord]
    let Pone : Word → Nat → Bool := fun z i =>
      let πg := fstWord z; let ent := sndWord (sndWord (sndWord πg))
      let ew := entryAt ent i; let a := fstWord ew; let w := sndWord ew
      decide (a.length ≤ pBound (fstWord πg).length) && decide (w.length ≤ (a.length + 2) ^ dA) && RA (pairWord a w) &&
        (List.range (fstWord (sndWord πg)).length).all (fun j => decide (i = j) || !(a == fstWord (entryAt ent j)))
    have hone : CorePolyTimeFn (fun q1 => [Pone (fstWord q1) (sndWord q1).length]) := by
      have hz1 := core_fst; have hui := core_snd; have hπ1 := core_fst_of hz1
      have hew : CorePolyTimeFn (fun q1 =>
          entryAt (sndWord (sndWord (sndWord (fstWord (fstWord q1))))) (sndWord q1).length) :=
        (core_comp core_lookupBMRowW_pub (core_pair (core_toUnary hui)
          (core_snd_of (core_snd_of (core_snd_of hπ1))))).of_eq fun _ => by
            simp only [entryAt, fstWord_pairWord, sndWord_pairWord]
      have ha := core_fst_of hew; have hw := core_snd_of hew
      exact (core_andBool (core_andBool (core_andBool
        (core_lenLe ha (BogdanovTrevisanAMDerandCore.core_polyUnary Cp Dp (core_fst_of hπ1)))
        (core_lenLe hw (core_polyPlusTwoUnary ha dA)))
        (core_comp_pred ((inBM_P_iff_corePolyTimeFn RA).mp hRA) (core_pair ha hw)))
        (core_boundedAll (P := Pnd) (core_fst_of (core_snd_of hπ1)) hnodup)).of_eq fun _ => by
          simp only [Pone, Pnd, entryAt, pBound, List.length_replicate]
    have c1 : CorePolyTimeFn (fun z => [decide ((fstWord (sndWord (fstWord z))).length = wordToNat (sndWord z))]) :=
      (core_comp core_lenEqWordToNat (core_pair hmU core_snd)).of_eq fun _ => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hoh := core_checkOracleHist ((corePolyTimeFn_iff_bmPolyTimeFn G.budget).mpr G.budget_fp)
      ((corePolyTimeFn_iff_bmPolyTimeFn G.nextQuery).mpr G.nextQuery_fp) core_fst hpf hhist hmU hent
    exact (core_andBool (core_andBool c1 (core_boundedAll (P := Pone) hmU hone)) hoh).of_eq fun _ => by
      simp only [validAll, checkCerts, Pone]
  have hwit : ∀ a : Word, ∃ w : Word,
      A a = true → w.length ≤ (a.length + 2) ^ dA ∧ RA (pairWord a w) = true := fun a => by
    by_cases ha : A a = true
    · obtain ⟨w, hw1, hw2⟩ := (hspecA a).mp ha; dsimp only [altQuantSat] at hw2; exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
    · exact ⟨[], fun h => absurd h ha⟩
  choose witFn hwit_spec using hwit
  let mkProof (pf : Word) : Word :=
    let tw := (ConstructiveKarpLipton.wordsUpTo (pBound pf.length)).filter A
    pairWord pf (pairWord (List.replicate tw.length true)
      (pairWord (runAdaptiveOracle G.nextQuery A pf (G.budget pf).length)
        (encodeWordList (tw.map fun a => pairWord a (witFn a)))))
  have hmk_valid : ∀ pf : Word, validAll (pairWord (mkProof pf) (adv pf.length)) = true := fun pf => by
    let tw := (ConstructiveKarpLipton.wordsUpTo (pBound pf.length)).filter A
    let rawList := tw.map fun a => pairWord a (witFn a)
    have hlookup : ∀ i (hi : i < tw.length),
        entryAt (encodeWordList rawList) i = pairWord tw[i] (witFn tw[i]) := fun i hi => by
      simpa [entryAt, rawList, List.getElem_map] using
        lookupBMRowW_encodeWordList (show i < rawList.length by simp [rawList, hi])
    have hnd_tw : tw.Nodup := (wordsUpTo_nodup _).filter _
    simp only [validAll, checkCerts, mkProof, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
      adv, wordToNat_natToBinMin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨rfl, fun i hi => ?_⟩, ?_⟩
    · rw [hlookup i hi]; simp only [fstWord_pairWord, sndWord_pairWord]
      have hf := List.mem_filter.mp (List.getElem_mem hi); have hws := hwit_spec tw[i] hf.2
      refine ⟨⟨⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp hf.1, hws.1⟩, hws.2⟩, fun j hj => ?_⟩
      rw [hlookup j hj, fstWord_pairWord]
      by_cases hij : i = j <;> [simp [hij];
        (simp only [hij, decide_false, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne]
         exact fun heq => hij ((List.Nodup.getElem_inj_iff hnd_tw).mp heq))]
    · have hrc := checkOracleHist_complete A (keyFn := fstWord) (ws := rawList) (hq_le pf) fun q hq =>
        ⟨fun hAq => ⟨pairWord q (witFn q), List.mem_map.mpr ⟨q, List.mem_filter.mpr
            ⟨(ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mpr hq, hAq⟩, rfl⟩, fstWord_pairWord _ _⟩,
         fun ⟨u, hu, hqu⟩ => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu; rw [fstWord_pairWord] at hqu; rw [← hqu]
            exact (List.mem_filter.mp ha).2⟩
      simpa [rawList] using hrc
  have hmk_poly : ∃ Ctot Dtot : Nat, ∀ pf : Word, (mkProof pf).length ≤ Ctot * (pf.length + 1) ^ Dtot := by
    let cw := 2 * Cp + (Cp + 3) ^ dA + 1; let dw := Nat.max Dp ((Dp + 1) * dA)
    let ce := Cc * (2 * cw + 2); let de := Dc + dw
    let c2 := 2 * wb.coeff + ce + 1; let d2 := Nat.max wb.deg de
    let c1 := 2 * Cc + c2 + 1; let d1 := Nat.max Dc d2
    refine ⟨2 * 1 + c1 + 1, Nat.max 1 d1, fun pf => ?_⟩
    let tw := (ConstructiveKarpLipton.wordsUpTo (pBound pf.length)).filter A
    have htw_le : tw.length ≤ Cc * (pf.length + 1) ^ Dc := hcu_le pf.length
    have hitem : ∀ u ∈ tw.map (fun a => pairWord a (witFn a)), u.length ≤ cw * (pf.length + 1) ^ dw := fun u hu => by
      obtain ⟨a, ham, rfl⟩ := List.mem_map.mp hu; have hf := List.mem_filter.mp ham
      have hal : a.length ≤ Cp * (pf.length + 1) ^ Dp := (ConstructiveKarpLipton.mem_wordsUpTo_iff _ _).mp hf.1
      have hwl : (witFn a).length ≤ (Cp + 3) ^ dA * (pf.length + 1) ^ ((Dp + 1) * dA) := by
        have ha' : a.length ≤ Cp * (pf.length + 1) ^ (Dp + 1) := poly_dom hal (Nat.le_refl _) (by omega)
        have := Nat.one_le_pow (Dp + 1) (pf.length + 1) (Nat.succ_pos _)
        have ha3 : a.length + 2 ≤ (Cp + 3) * (pf.length + 1) ^ (Dp + 1) := by rw [Nat.add_mul]; nlinarith
        have hp := Nat.pow_le_pow_left ha3 dA; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
        exact Nat.le_trans (hwit_spec a hf.2).1 hp
      exact pairWord_poly_bound hal hwl
    have hent := encodeWordList_poly_bound (hm := by simpa [List.length_map] using htw_le) hitem
    have hhist : (runAdaptiveOracle G.nextQuery A pf (G.budget pf).length).length ≤
        wb.coeff * (pf.length + 1) ^ wb.deg := by rw [runAdaptiveOracle_length]; exact wb.toPolyWitness.len_le pf
    exact pairWord_poly_bound (by simp : pf.length ≤ 1 * (pf.length + 1) ^ 1)
      (pairWord_poly_bound (by simpa using htw_le) (pairWord_poly_bound hhist hent))
  obtain ⟨Ctot, Dtot, hmk_len⟩ := hmk_poly
  let fSel : SelectorAdvicePS L (kLogBound cAdv) :=
    { trans := fun z => let πg := fstWord z
        if validAll z then G.outFn (pairWord (fstWord πg) (fstWord (sndWord (sndWord πg)))) else none
      trans_fp := bmPartialPolyTimeFn_guard hvalid_inP (bmPartialPolyTimeFn_comp G.outFn_fp
        (bmPolyTimeFn_pair (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst)
          (bmPolyTimeFn_comp bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_snd
            (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_fst)))))
      sel := fun πg => List.replicate (fstWord πg).length true
      sel_fp := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_toUnary core_fst)
      sel_unary := fun _ => BBS86.all_true_replicate _
      adv := adv
      adv_len := hadv_len
      sound := fun πg x h => by
        dsimp only at h; split_ifs at h with hv
        simp only [validAll, checkCerts, adv, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
          wordToNat_natToBinMin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
        rcases hv with ⟨⟨hm_eq, hentries⟩, hoh⟩
        let m := (fstWord (sndWord πg)).length; let ent := sndWord (sndWord (sndWord πg))
        let entries := (List.range m).map fun i => (fstWord (entryAt ent i), sndWord (entryAt ent i))
        let VA : Word → Word → Bool := fun a w => decide (w.length ≤ (a.length + 2) ^ dA) && RA (pairWord a w)
        have hVA_s : ∀ a w, VA a w = true → A a = true := fun a w hw => by
          simp only [VA, Bool.and_eq_true, decide_eq_true_eq] at hw; exact (hspecA a).mpr ⟨w, hw.1, hw.2⟩
        have hnd : (entries.map Prod.fst).Nodup := by
          rw [show entries.map Prod.fst = (List.range m).map (fun i => fstWord (entryAt ent i))
            by simp [entries, List.map_map], List.nodup_map_iff_inj_on List.nodup_range]
          intro i hi j hj heq; rw [List.mem_range] at hi hj
          rcases (hentries i hi).2 j hj with hij | hne <;> [exact hij; exact absurd heq hne]
        have hchk : guardedCensusCheck VA (pBound (fstWord πg).length)
            (BBS86.censusUpTo A (pBound (fstWord πg).length)) entries = true := by
          simp only [guardedCensusCheck, unguardedCensusCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨⟨⟨by simpa [entries, m] using hm_eq, hnd⟩, fun p hp => ?_⟩, fun p hp => ?_⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; have hi' := (hentries i (List.mem_range.mp hi)).1
            simp only [VA, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi'.1.2, hi'.2⟩
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; exact (hentries i (List.mem_range.mp hi)).1.1.1
        have hset := bkm09_guarded_census_set_eq hVA_s hchk
        have hhist_true := checkOracleHist_sound A (hq_le (fstWord πg)) (fun q hq => by
            rw [← hset q hq]; apply Bool.eq_iff_iff.mpr
            simp only [entries, List.any_eq_true, List.mem_range, List.mem_map, decide_eq_true_eq, beq_iff_eq]
            exact ⟨fun ⟨i, hi, heq⟩ => ⟨(_, _), ⟨i, hi, rfl⟩, heq⟩,
              fun ⟨_, ⟨i, hi, hp⟩, hf⟩ => ⟨i, hi, by rw [← hp] at hf; exact hf⟩⟩) hoh
        simp only [fstWord_pairWord] at h; rw [hhist_true] at h; exact G.sound (fstWord πg) x h
      complete := fun x hx => by
        obtain ⟨pf, hpf⟩ := G.complete x hx; refine ⟨mkProof pf, ?_⟩; have hv := hmk_valid pf
        simp only [mkProof, fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hv ⊢
        simp only [hv, ↓reduceIte]; exact hpf }
  have hsim_sel : psSimulates fSel.toSemantic G.toSemantic :=
    ⟨Ctot, Dtot, fun pf x hpf => ⟨mkProof pf, hmk_len pf, by
      dsimp only [SelectorAdvicePS.toSemantic, SelectorAdvicePS.eval, fSel]; have hv := hmk_valid pf
      simp only [mkProof, fstWord_pairWord, sndWord_pairWord, List.length_replicate] at hv ⊢
      simp only [hv, ↓reduceIte]; exact hpf⟩⟩
  obtain ⟨fIn, hfIn_peq⟩ := bkm09_prop3_selector_to_input_advice_pequiv (fun h => kLogBound_mono cAdv h) fSel
  exact ⟨cAdv, fIn, psSimulates_trans hsim_sel (psPSimulates_imp_psSimulates hfIn_peq.1)⟩
/-- **Repaired BKM09 Theorem 4 (`PS/log ↔ PS^A`):** For `L ∈ coNP`, `PS/log` and `PS^A` (`A ∈ SPARSE ∩ NP`)
mutually polynomially simulate each other. -/
theorem bkm09_thm4_ps_log_iff_sparse_np_oracle {L : Word → Bool} (hcoNP : InBM_PiP 1 L) :
    (∀ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)),
      ∃ (A : Word → Bool) (G : OracleProofSystem A L),
        BBS86.IsSparse A ∧ InBM_SigmaP 1 A ∧ psSimulates G.toSemantic f.toSemantic) ∧
    (∀ (A : Word → Bool) (G : OracleProofSystem A L), BBS86.IsSparse A → InBM_SigmaP 1 A →
      ∃ (c : Nat) (f : InputAdvicePS L (kLogBound c)), psSimulates f.toSemantic G.toSemantic) :=
  ⟨fun _ f =>
      let ⟨A, G, hS, hN, _, hs⟩ := bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle hcoNP f; ⟨A, G, hS, hN, hs⟩,
   fun _ G hS hN => bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log hS hN G⟩
/-- **BKM09 Corollary 5 (`bkm09_cor5_simple_census_advice`):** Every `PS/log` system for `L ∈ coNP`
is simulated by an `InputAdvicePS L (kLogBound c')` using sparse-`NP` census advice. -/
theorem bkm09_cor5_simple_census_advice {L : Word → Bool} (hcoNP : InBM_PiP 1 L) {c : Nat}
    (f : SelectorAdvicePS L (kLogBound c)) :
    ∃ (A : Word → Bool) (c' : Nat) (g : InputAdvicePS L (kLogBound c')),
      BBS86.IsSparse A ∧ InBM_SigmaP 1 A ∧ psSimulates g.toSemantic f.toSemantic := by
  obtain ⟨A, G, hS, hN, _, h1⟩ := bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle hcoNP f
  obtain ⟨c', g, h2⟩ := bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log hS hN G
  exact ⟨A, c', g, hS, hN, psSimulates_trans h1 h2⟩
/-- **Proposition 5 & Corollaries 6–7 (`bkm09_prop5_and_cors6_7_conp_ps1_and_pslog`):**
For `L ∈ coNP`, poly-bounded `PS/log` ↔ poly-bounded `PS^A` (`A ∈ SPARSE ∩ NP`); every tally set has linear `PS/1`. -/
theorem bkm09_prop5_and_cors6_7_conp_ps1_and_pslog :
    (∀ {L : Word → Bool}, InBM_PiP 1 L →
      ((∃ (c : Nat) (f : SelectorAdvicePS L (kLogBound c)), f.toSemantic.IsPolyBounded) ↔
       (∃ (A : Word → Bool) (G : OracleProofSystem A L),
         BBS86.IsSparse A ∧ InBM_SigmaP 1 A ∧ G.toSemantic.IsPolyBounded))) ∧
    (∀ {T : Word → Bool}, BBS86.IsTally T →
      ∃ f : InputAdvicePS T (fun _ => 1), f.toSemantic.tBounded (fun n => n)) := by
  refine ⟨fun {L} hco => ⟨fun ⟨_, f, hpb⟩ =>
      let ⟨A, G, hS, hN, _, hs⟩ := bkm09_thm4_1_ps_log_simulated_by_sparse_np_oracle hco f
      ⟨A, G, hS, hN, psSimulates_preserves_polyBounded hs hpb⟩,
    fun ⟨_, G, hS, hN, hpb⟩ => by
      obtain ⟨c, f, hs⟩ := bkm09_thm4_2_sparse_np_oracle_simulated_by_ps_log hS hN G
      rcases psSimulates_preserves_polyBounded hs hpb with ⟨cf, df, hfb⟩
      exact ⟨c, f.toSelector, cf, df, fun x hx =>
        let ⟨π, hl, he⟩ := hfb x hx; ⟨π, hl, by change f.toSelector.eval π = _; rwa [f.toSelector_eval]⟩⟩⟩,
    fun {T} hT => ?_⟩
  let fT : InputAdvicePS T (fun _ => 1) :=
    { trans := fun z => if (fstWord z == List.replicate (fstWord z).length true) && (sndWord z == [true])
        then some (fstWord z) else none
      trans_fp := bmPartialPolyTimeFn_guard ((inBM_P_iff_corePolyTimeFn _).mpr
        (core_andBool (core_eq core_fst (core_toUnary core_fst)) (core_eq core_snd (core_const [true]))))
        (bmPartialPolyTimeFn_some bmPolyTimeFn_fst)
      adv := fun n => if T (List.replicate n true) then [true] else []
      adv_len := fun _ => by split_ifs <;> simp
      sound := fun π x h => by
        simp only [fstWord_pairWord, sndWord_pairWord] at h
        by_cases hTn : T (List.replicate π.length true) = true
        · simp only [hTn, ↓reduceIte, beq_self_eq_true, Bool.and_true] at h; split_ifs at h with hun
          cases h; rwa [beq_iff_eq.mp hun]
        · simp [hTn] at h
      complete := fun x hx => ⟨x, by
        simp [fstWord_pairWord, sndWord_pairWord, ← BBS86.eq_replicate_true_of_all_true (hT x hx), hx]⟩ }
  exact ⟨fT, fun x hx => ⟨x, Nat.le_refl _, by
    simpa [InputAdvicePS.toSemantic, InputAdvicePS.eval, fT, fstWord_pairWord, sndWord_pairWord,
      ← BBS86.eq_replicate_true_of_all_true (hT x hx)] using hx⟩⟩

end PNP.BKM09AdviceAndSparseOracleProofCore
