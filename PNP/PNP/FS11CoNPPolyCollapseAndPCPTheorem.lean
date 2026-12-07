/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import PNP.FS11ORDistillationCoverCore
import PNP.YapThirdLevelCollapseCore
import PNP.ProofSystemsWithAdviceCore

/-!
# `OR`-Distillation ⇒ `coNP/poly`, the Third-Level Collapse, and Succinct `PCP`s (Part 3)

This module turns the covering lemma of `PNP.FS11ORDistillationCoverCore` into the three main
consequences of Fortnow and Santhanam (JCSS 2011).

## Theorem 1: `OR`-distillation ⇒ `coNP/poly` (`hasPolyORDistillation_implies_inCoNPPoly`)

If `L` has a `BinaryMachine` polynomial-time `OR`-distillation `f` of output length `c · (n + 1)^k`
into an arbitrary target set `B`, then `L ∈ InCoNPPoly`, the uniform-verifier class of
`PNP.BogdanovTrevisanAMDerandCore`. The advice for length `n` is the `encodeWordList` encoding of
the at most `n + 1` covering strings. A witness for `x ∉ L` is a word
`pairWord u (pairWord v (pairWord pre suf))`; the explicit polynomial-time verifier
`fs11Verifier f` checks `|pre| = |u| · |x|`, `|suf| = |v| · |x|`, and that
`f (1^|x| 0 · pre · x · suf)` occurs in the advice list (by a linear `listSearchRaw` scan). The
length checks make `pre · x · suf` a genuine block tuple containing `x`, which is all that soundness
needs.

## Theorem 2: the third-level collapse (`satWord_hasPolyORDistillation_sigma3_iff_pi3`)

Combining Theorem 1 for `SAT` (`SATCertificate.satWord`) with Yap's theorem
(`PNP.YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3`) gives
`Σ₃ᵖ = Π₃ᵖ` in the clocked `BinaryMachine` alternation model. The same holds when `SAT` merely has
a polynomial-time `OR`-composition plus a polynomial compression (Bodlaender–Downey–Fellows–
Hermelin), and dually a polynomial-time `AND`-distillation of `L` places `L` in `NP/poly`.

## Theorem 3: succinct `PCP`s (`succinctPCP_orComposition_isORDistillation`)

A `SuccinctPCP` for `L` with respect to a witness-length parameter `wit` is a non-adaptive
`q`-query verifier with perfect completeness and soundness `1/2` whose proof length `ℓ (wit x)`
depends only on the witness length, while the number of random bits may depend on `|x|`. Collapsing
the random strings to the *set* of constraints they induce (`constraintSet`) loses no information
about satisfiability (`sat_iff_cspSat`), and a set of `q`-ary constraints over `ℓ` proof bits is
described by `ℓ^q · 2^(2^q)` bits (`encodeCSP`), independent of `|x|`. Together with an
`OR`-composition that does not increase the witness length (for `SAT`: the disjunction of formulas
over shared variables) this is an `OR`-distillation, so Theorems 1 and 2 apply.

## Scope

* The `BinaryMachine` model and the classes `InCoNPPoly`, `InBM_Sigma3`, `InBM_Pi3` are those of
  the imported modules. Polynomial-time computability of the composed `PCP` map is taken as a
  hypothesis (in Fortnow–Santhanam it follows from the logarithmic randomness of the verifier).
* The `AND`-distillation direction for `NP` languages (Drucker, SIAM J. Comput. 2015) uses
  statistical arguments that are not formalized here; only the dual statement
  "`AND`-distillation ⇒ `NP/poly`" is proved.
* Bounded-error randomized distillations are defined in `PNP.FS11InstanceCompressionCore` but the
  randomized version of Theorem 1 is not formalized.
-/

namespace PNP.FS11CoNPPolyCollapseAndPCPTheorem

open PNP.FS11InstanceCompressionCore
open PNP.FS11ORDistillationCoverCore
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  core_const core_fst core_snd core_comp core_pair core_append core_eq core_unaryLenMul
  core_tailW_of core_fst_of core_snd_of bmPolyTimeFn_comp)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length fstWord_pairWord
  sndWord_pairWord encodeWordList encodeWordList_length_le listSearchRaw listSearchRaw_spec)
open PNP.BogdanovTrevisanAMDerandCore (InNPPoly InCoNPPoly)

/-! ## Section 1: The `coNP/poly` verifier -/

/-- The instance `x` inside a verifier packet `pairWord (pairWord x a) w`. -/
def pktX (pkt : Word) : Word := fstWord (fstWord pkt)

/-- The advice `a` inside a verifier packet `pairWord (pairWord x a) w`. -/
def pktAdv (pkt : Word) : Word := sndWord (fstWord pkt)

/-- The unary count `u` of a witness `pairWord u (pairWord v (pairWord pre suf))`. -/
def witU (w : Word) : Word := fstWord w

/-- The unary count `v` of a witness `pairWord u (pairWord v (pairWord pre suf))`. -/
def witV (w : Word) : Word := fstWord (sndWord w)

/-- The prefix `pre` of a witness `pairWord u (pairWord v (pairWord pre suf))`. -/
def witPre (w : Word) : Word := fstWord (sndWord (sndWord w))

/-- The suffix `suf` of a witness `pairWord u (pairWord v (pairWord pre suf))`. -/
def witSuf (w : Word) : Word := sndWord (sndWord (sndWord w))

/-- The witness word `pairWord u (pairWord v (pairWord pre suf))`. -/
def witnessWord (u v pre suf : Word) : Word := pairWord u (pairWord v (pairWord pre suf))

/-- The four witness projections invert `witnessWord`. -/
theorem wit_witnessWord (u v pre suf : Word) :
    witU (witnessWord u v pre suf) = u ∧ witV (witnessWord u v pre suf) = v ∧
      witPre (witnessWord u v pre suf) = pre ∧ witSuf (witnessWord u v pre suf) = suf := by
  simp [witU, witV, witPre, witSuf, witnessWord]

/-- The word on which the verifier evaluates the distillation: `1^|x| 0 · pre · x · suf`. -/
def assembled (x pre suf : Word) : Word := header x.length ++ (pre ++ (x ++ suf))

/-- Advice membership test: scan the `encodeWordList`-encoded list `a` for the word `y`. -/
def memAdvice (a y : Word) : Bool :=
  (listSearchRaw (fun y w => y == w) (fun _ _ => [true]) a y).tail == [true]

/-- `memAdvice` decides membership in an encoded list. -/
theorem memAdvice_encodeWordList (ys : List Word) (y : Word) :
    memAdvice (encodeWordList ys) y = true ↔ y ∈ ys := by
  unfold memAdvice
  rw [listSearchRaw_spec]
  cases h : ys.find? (fun w => y == w) with
  | none =>
      simp only [beq_iff_eq, List.nil_eq, reduceCtorEq, false_iff]
      intro hy
      have := List.find?_eq_none.mp h y hy
      simp at this
  | some w =>
      simp only [beq_self_eq_true, true_iff]
      have hw := List.find?_some h
      have hmem := List.mem_of_find?_eq_some h
      simp only [beq_iff_eq] at hw
      exact hw ▸ hmem

/-- Comparing two unary words decides equality of their lengths. -/
theorem replicate_beq_replicate (a b : ℕ) :
    (List.replicate a true == List.replicate b true) = true ↔ a = b := by
  rw [beq_iff_eq]
  constructor
  · intro h
    simpa using congrArg List.length h
  · rintro rfl
    rfl

/-- The Fortnow–Santhanam `coNP/poly` verifier for the complement of `L`, built from the
distillation `f`: on packet `pairWord (pairWord x a) w` it accepts iff `|pre| = |u| · |x|`,
`|suf| = |v| · |x|`, and `f (1^|x| 0 · pre · x · suf)` occurs in the encoded advice list `a`. -/
def fs11Verifier (f : Word → Word) (pkt : Word) : Word :=
  [(List.replicate ((witU (sndWord pkt)).length * (pktX pkt).length) true ==
      List.replicate (witPre (sndWord pkt)).length true) &&
    (List.replicate ((witV (sndWord pkt)).length * (pktX pkt).length) true ==
      List.replicate (witSuf (sndWord pkt)).length true) &&
    memAdvice (pktAdv pkt)
      (f (assembled (pktX pkt) (witPre (sndWord pkt)) (witSuf (sndWord pkt))))]

/-- Specification of `fs11Verifier` on an arbitrary witness `w`. -/
theorem fs11Verifier_spec (f : Word → Word) (x a w : Word) :
    fs11Verifier f (pairWord (pairWord x a) w) = [true] ↔
      (witPre w).length = (witU w).length * x.length ∧
        (witSuf w).length = (witV w).length * x.length ∧
        memAdvice a (f (assembled x (witPre w) (witSuf w))) = true := by
  simp only [fs11Verifier, pktX, pktAdv, fstWord_pairWord, sndWord_pairWord, List.cons.injEq,
    and_true, Bool.and_eq_true, replicate_beq_replicate]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1.symm, h2.symm, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.symm, h2.symm⟩, h3⟩

/-- The verifier is computable by a `CorePolyTimeFn` term whenever the distillation is. -/
theorem core_fs11Verifier {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fs11Verifier f) := by
  have hx : CorePolyTimeFn pktX := core_fst_of core_fst
  have ha : CorePolyTimeFn pktAdv := core_snd_of core_fst
  have hu : CorePolyTimeFn (fun pkt => witU (sndWord pkt)) := core_fst_of core_snd
  have hv : CorePolyTimeFn (fun pkt => witV (sndWord pkt)) := core_fst_of (core_snd_of core_snd)
  have hpre : CorePolyTimeFn (fun pkt => witPre (sndWord pkt)) :=
    core_fst_of (core_snd_of (core_snd_of core_snd))
  have hsuf : CorePolyTimeFn (fun pkt => witSuf (sndWord pkt)) :=
    core_snd_of (core_snd_of (core_snd_of core_snd))
  have hhead : CorePolyTimeFn (fun pkt => header (pktX pkt).length) :=
    (core_append (core_unaryLenMul hx (core_const [true])) (core_const [false])).of_eq
      fun pkt => by simp [header]
  have hasm : CorePolyTimeFn
      (fun pkt => assembled (pktX pkt) (witPre (sndWord pkt)) (witSuf (sndWord pkt))) :=
    (core_append hhead (core_append hpre (core_append hx hsuf))).of_eq fun pkt => rfl
  have hfe := core_comp hf hasm
  have hsearch := PNP.HeytingFPBinaryBridge.core_listSearch (ok := fun y w => y == w)
    (ans := fun _ _ => [true]) (core_eq core_fst core_snd) (core_const [true])
  have hmem : CorePolyTimeFn (fun pkt => [memAdvice (pktAdv pkt)
      (f (assembled (pktX pkt) (witPre (sndWord pkt)) (witSuf (sndWord pkt))))]) :=
    (core_eq (core_tailW_of (core_comp hsearch (core_pair ha hfe))) (core_const [true])).of_eq
      fun pkt => by simp [memAdvice]
  have h1 := core_eq (core_unaryLenMul hu hx) (core_unaryLenMul hpre (core_const [true]))
  have h2 := core_eq (core_unaryLenMul hv hx) (core_unaryLenMul hsuf (core_const [true]))
  have h12 := PNP.BogdanovTrevisanAMDerandCore.core_andBit h1 h2
  exact (PNP.BogdanovTrevisanAMDerandCore.core_andBit h12 hmem).of_eq fun pkt => by
    simp [fs11Verifier]

/-- The verifier is `BinaryMachine` polynomial-time whenever the distillation is. -/
theorem bmPolyTimeFn_fs11Verifier {f : Word → Word} (hf : BMPolyTimeFn f) :
    BMPolyTimeFn (fs11Verifier f) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    (core_fs11Verifier ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf))

/-! ## Section 2: Soundness and completeness of the verifier -/

/-- **Soundness.** If every advice word lies outside `B`, any witness accepted by the verifier
certifies `x ∉ L`. -/
theorem fs11Verifier_sound {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) {ys : List Word} (hys : ∀ y ∈ ys, ¬B y) {x w : Word}
    (hV : fs11Verifier f (pairWord (pairWord x (encodeWordList ys)) w) = [true]) :
    L x = false := by
  obtain ⟨h1, h2, h3⟩ := (fs11Verifier_spec f x _ w).mp hV
  obtain ⟨zs, hzs, hx, _, heq⟩ := exists_blockTuple_of_split (n := x.length) rfl h1 h2
  rw [memAdvice_encodeWordList] at h3
  unfold assembled at h3
  rw [heq] at h3
  exact eq_false_of_image_mem_advice hf hys hzs hx h3

/-- The advice list of `orDistillation_advice` at length `n`. -/
noncomputable def fs11Advice {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) (n : ℕ) : List Word :=
  Classical.choose (orDistillation_advice hf n)

/-- Defining property of `fs11Advice`. -/
theorem fs11Advice_spec {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) (n : ℕ) :
    (fs11Advice hf n).length ≤ n + 1 ∧ (∀ y ∈ fs11Advice hf n, y.length ≤ p n ∧ ¬B y) ∧
      ∀ x : Word, x.length = n → L x = false →
        ∃ zs : List Word, BlockTuple n zs ∧ zs.length = p n + 1 ∧ x ∈ zs ∧
          f (tupleWord n zs) ∈ fs11Advice hf n :=
  Classical.choose_spec (orDistillation_advice hf n)

/-- Polynomial bound on the encoded advice: `(n + 1) · (2 · c · (n + 1)^k + 1) ≤
(2c + 1) · (n + 1)^(k + 1)`. -/
theorem advice_length_le {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {c k : ℕ}
    (hf : IsORDistillation L B f (polyBound c k)) (n : ℕ) :
    (encodeWordList (fs11Advice hf n)).length ≤ (2 * c + 1) * (n + 1) ^ (k + 1) := by
  obtain ⟨hlen, hys, _⟩ := fs11Advice_spec hf n
  have h := encodeWordList_length_le (polyBound c k n) (fs11Advice hf n) fun y hy => (hys y hy).1
  have h2 : (fs11Advice hf n).length * (2 * polyBound c k n + 1) ≤
      (n + 1) * (2 * polyBound c k n + 1) := Nat.mul_le_mul_right _ hlen
  have hpow : (n + 1) ^ (k + 1) = (n + 1) ^ k * (n + 1) := pow_succ (n + 1) k
  have hge : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) _
  have h3 : (n + 1) * (2 * polyBound c k n + 1) = 2 * c * (n + 1) ^ (k + 1) + (n + 1) := by
    unfold polyBound
    rw [hpow]
    ring
  have h4 : (2 * c + 1) * (n + 1) ^ (k + 1) = 2 * c * (n + 1) ^ (k + 1) + (n + 1) ^ (k + 1) := by
    ring
  omega

/-- **Completeness.** For every no-instance `x` there is a witness of length at most
`(2c + 3) · (|x| + 1)^(k + 1)` accepted by the verifier with the advice for length `|x|`. -/
theorem fs11Verifier_complete {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {c k : ℕ}
    (hf : IsORDistillation L B f (polyBound c k)) {x : Word} (hLx : L x = false) :
    ∃ w : Word, w.length ≤ (2 * c + 3) * (x.length + 1) ^ (k + 1) ∧
      fs11Verifier f (pairWord (pairWord x (encodeWordList (fs11Advice hf x.length))) w) =
        [true] := by
  obtain ⟨_, _, hcov⟩ := fs11Advice_spec hf x.length
  obtain ⟨zs, hzs, hzlen, hx, hy⟩ := hcov x rfl hLx
  obtain ⟨s, r, rfl, hs, hr, htw⟩ := tupleWord_split_of_mem hzs.2 hx
  refine ⟨witnessWord (List.replicate s.length true) (List.replicate r.length true) s.flatten
    r.flatten, ?_, ?_⟩
  · have hsr : s.length + r.length = polyBound c k x.length := by
      simp only [List.length_append, List.length_cons] at hzlen
      omega
    have hsn : s.length * x.length + r.length * x.length = polyBound c k x.length * x.length := by
      rw [← Nat.add_mul, hsr]
    have hpow : c * (x.length + 1) ^ (k + 1) =
        polyBound c k x.length * x.length + polyBound c k x.length := by
      unfold polyBound
      rw [Nat.pow_succ]
      ring
    have hone : 1 ≤ (x.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [witnessWord, pairWord_length, List.length_replicate, hs, hr]
    nlinarith
  · obtain ⟨hu, hv, hpre, hsuf⟩ := wit_witnessWord (List.replicate s.length true)
      (List.replicate r.length true) s.flatten r.flatten
    rw [fs11Verifier_spec, hu, hv, hpre, hsuf, memAdvice_encodeWordList]
    refine ⟨by rw [hs, List.length_replicate], by rw [hr, List.length_replicate], ?_⟩
    unfold assembled
    rw [← htw]
    exact hy

/-! ## Section 3: Theorem 1 — `OR`-distillation ⇒ `coNP/poly` -/

/-- **Theorem 1 (Fortnow–Santhanam 2011).** If `L` has a polynomial-time `OR`-distillation of
polynomial output length into any target set, then `L ∈ coNP/poly` (`InCoNPPoly`), with advice of
length `(2c + 1)(n + 1)^(k+1)` and witnesses of length `(2c + 3)(n + 1)^(k+1)`. -/
theorem hasPolyORDistillation_implies_inCoNPPoly {L : Word → Bool}
    (h : HasPolyORDistillation L) : InCoNPPoly L := by
  obtain ⟨B, f, c, k, hfp, hf⟩ := h
  refine ⟨fs11Verifier f, 2 * c + 1, k + 1, 2 * c + 3, k + 1,
    fun n => encodeWordList (fs11Advice hf n), bmPolyTimeFn_fs11Verifier hfp,
    advice_length_le hf, fun x => ?_⟩
  constructor
  · intro hx
    have hLx : L x = false := by simpa using hx
    exact fs11Verifier_complete hf hLx
  · rintro ⟨w, _, hV⟩
    have hLx := fs11Verifier_sound hf (fun y hy => ((fs11Advice_spec hf _).2.1 y hy).2) hV
    simp [hLx]

/-- Theorem 1 in the advice-proof-system vocabulary of `PNP.ProofSystemsWithAdviceCore`. -/
theorem hasPolyORDistillation_implies_inCoNPWithPolyAdvice {L : Word → Bool}
    (h : HasPolyORDistillation L) : PNP.ProofSystemsWithAdvice.InCoNPWithPolyAdvice L :=
  (PNP.ProofSystemsWithAdvice.inCoNPWithPolyAdvice_iff_inCoNPPoly L).mpr
    (hasPolyORDistillation_implies_inCoNPPoly h)

/-- **Dual of Theorem 1.** A polynomial-time `AND`-distillation of `L` places `L` in `NP/poly`. -/
theorem hasPolyANDDistillation_implies_inNPPoly {L : Word → Bool}
    (h : HasPolyANDDistillation L) : InNPPoly L :=
  (PNP.BogdanovTrevisanAMDerandCore.inCoNPPoly_neg_iff_inNPPoly L).mp
    (hasPolyORDistillation_implies_inCoNPPoly ((hasPolyANDDistillation_iff_neg L).mp h))

/-- **Bodlaender–Downey–Fellows–Hermelin + Fortnow–Santhanam.** A parameterized problem with a
polynomial-time `OR`-composition and a polynomial-time polynomial compression lies in
`coNP/poly`. -/
theorem orComposition_compression_implies_inCoNPPoly {L : Word → Bool} {κ : Word → ℕ}
    {B : Word → Prop} {g C : Word → Word} {c a d b : ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition L κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hC : IsCompression L κ B C (polyBound c a)) (hCp : BMPolyTimeFn C) : InCoNPPoly L :=
  hasPolyORDistillation_implies_inCoNPPoly (hasPolyORDistillation_of_composition hκ hg hgp hC hCp)

/-- Polynomial kernels for `OR`-compositional problems also force `coNP/poly`. -/
theorem orComposition_kernel_implies_inCoNPPoly {L : Word → Bool} {κ : Word → ℕ}
    {g K : Word → Word} {c a d b : ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition L κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hK : IsKernelization L κ K (polyBound c a)) (hKp : BMPolyTimeFn K) : InCoNPPoly L :=
  hasPolyORDistillation_implies_inCoNPPoly (hasPolyORDistillation_of_kernel hκ hg hgp hK hKp)

/-! ## Section 4: Theorem 2 — the third-level collapse via Yap's theorem -/

/-- **Theorem 2 (Fortnow–Santhanam + Yap).** A polynomial-time `OR`-distillation of `SAT` puts
`SAT` in `coNP/poly`, hence every clocked `Π₃ᵖ` language is in `Σ₃ᵖ`. -/
theorem satWord_hasPolyORDistillation_pi3_subset_sigma3
    (h : HasPolyORDistillation SATCertificate.satWord) {L : Word → Bool}
    (hL : YapThirdLevelCollapseCore.InBM_Pi3 L) : ClockedAlternationCore.InBM_Sigma3 L :=
  YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Pi3_subset_inBM_Sigma3
    (hasPolyORDistillation_implies_inCoNPPoly h) hL

/-- **Theorem 2, symmetric form.** A polynomial-time `OR`-distillation of `SAT` gives
`Σ₃ᵖ = Π₃ᵖ` in the clocked alternation model. -/
theorem satWord_hasPolyORDistillation_sigma3_iff_pi3
    (h : HasPolyORDistillation SATCertificate.satWord) (L : Word → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L :=
  YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3
    (hasPolyORDistillation_implies_inCoNPPoly h) L

/-- Parameterized form of Theorem 2: if `SAT` (with any length-bounded parameter) has a
polynomial-time `OR`-composition and a polynomial-time polynomial compression, then
`Σ₃ᵖ = Π₃ᵖ`. -/
theorem satWord_composition_compression_sigma3_iff_pi3 {κ : Word → ℕ} {B : Word → Prop}
    {g C : Word → Word} {c a d b : ℕ} (hκ : LengthBoundedParam κ)
    (hg : IsORComposition SATCertificate.satWord κ g (polyBound d b)) (hgp : BMPolyTimeFn g)
    (hC : IsCompression SATCertificate.satWord κ B C (polyBound c a)) (hCp : BMPolyTimeFn C)
    (L : Word → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L :=
  satWord_hasPolyORDistillation_sigma3_iff_pi3
    (hasPolyORDistillation_of_composition hκ hg hgp hC hCp) L

/-! ## Section 5: Theorem 3 — succinct `PCP`s -/

/-- A `q`-query constraint over a proof of `ℓ` bits: the queried positions and the accepting
predicate on the answers. -/
abbrev Constraint (q ℓ : ℕ) : Type := (Fin q → Fin ℓ) × ((Fin q → Bool) → Bool)

/-- A constraint holds for the proof `π` when its predicate accepts the queried bits. -/
def Constraint.holds {q ℓ : ℕ} (c : Constraint q ℓ) (π : Fin ℓ → Bool) : Bool :=
  c.2 fun i => π (c.1 i)

/-- A set of constraints is satisfiable when one proof satisfies all of them. -/
def CSPSat {q ℓ : ℕ} (S : Finset (Constraint q ℓ)) : Prop :=
  ∃ π : Fin ℓ → Bool, ∀ c ∈ S, c.holds π = true

/-- A succinct non-adaptive `PCP` for `L` with `q` queries and proof length `ℓ (wit x)` depending
only on the witness-length parameter `wit x`: on instance `x` the verifier uses `rand x` random bits
(which may grow with `|x|`), each random string determines one constraint, completeness is perfect,
and on a no-instance every proof is rejected by at least half of the random strings. -/
structure SuccinctPCP (L : Word → Bool) (wit : Word → ℕ) (q : ℕ) (ℓ : ℕ → ℕ) where
  -- Number of random bits used on instance `x`.
  rand : Word → ℕ
  -- The constraint checked on instance `x` with random string `r`.
  query : (x : Word) → Fin (2 ^ rand x) → Constraint q (ℓ (wit x))
  -- Perfect completeness: yes-instances have a proof accepted on every random string.
  complete : ∀ x, L x = true → ∃ π : Fin (ℓ (wit x)) → Bool, ∀ r, (query x r).holds π = true
  -- Soundness `1/2`: on a no-instance every proof is rejected by half of the random strings.
  sound : ∀ x, L x = false → ∀ π : Fin (ℓ (wit x)) → Bool,
    2 ^ rand x ≤ 2 * (Finset.univ.filter fun r => (query x r).holds π = false).card

/-- The set of constraints induced by all random strings on instance `x`. -/
def constraintSet {L : Word → Bool} {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : SuccinctPCP L wit q ℓ) (x : Word) : Finset (Constraint q (ℓ (wit x))) :=
  Finset.univ.image (P.query x)

/-- **Collapse of a `PCP` to a constraint set.** `x ∈ L` iff the induced constraint set is
satisfiable; only positivity of the rejection probability is used for soundness. -/
theorem sat_iff_cspSat {L : Word → Bool} {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : SuccinctPCP L wit q ℓ) (x : Word) : L x = true ↔ CSPSat (constraintSet P x) := by
  constructor
  · intro hx
    obtain ⟨π, hπ⟩ := P.complete x hx
    refine ⟨π, fun c hc => ?_⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
    exact hπ r
  · rintro ⟨π, hπ⟩
    by_contra hx
    have hxf : L x = false := by simpa using hx
    have hs := P.sound x hxf π
    have hpos : 0 < (Finset.univ.filter fun r => (P.query x r).holds π = false).card := by
      have : 1 ≤ 2 ^ P.rand x := Nat.one_le_two_pow
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    have hrf := (Finset.mem_filter.mp hr).2
    have hrt := hπ (P.query x r) (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    rw [hrf] at hrt
    cases hrt

/-- Number of possible `q`-query constraints over `ℓ` proof bits: `ℓ^q · 2^(2^q)`. -/
theorem card_constraint (q ℓ : ℕ) : Fintype.card (Constraint q ℓ) = ℓ ^ q * 2 ^ 2 ^ q := by
  simp [Constraint, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Encoding of a constraint set over `ℓ` proof bits: the header `1^ℓ 0` followed by the
characteristic vector of the set over all `ℓ^q · 2^(2^q)` possible constraints. -/
noncomputable def encodeCSP {q ℓ : ℕ} (S : Finset (Constraint q ℓ)) : Word :=
  header ℓ ++ List.ofFn fun i : Fin (Fintype.card (Constraint q ℓ)) =>
    decide ((Fintype.equivFin (Constraint q ℓ)).symm i ∈ S)

/-- Exact length of `encodeCSP`: `ℓ + 1 + ℓ^q · 2^(2^q)`, independent of the instance size. -/
theorem encodeCSP_length {q ℓ : ℕ} (S : Finset (Constraint q ℓ)) :
    (encodeCSP S).length = ℓ + 1 + ℓ ^ q * 2 ^ 2 ^ q := by
  simp [encodeCSP]

/-- `encodeCSP` is injective, also across different proof lengths. -/
theorem encodeCSP_inj {q ℓ ℓ' : ℕ} {S : Finset (Constraint q ℓ)} {S' : Finset (Constraint q ℓ')}
    (h : encodeCSP S' = encodeCSP S) : ∃ hl : ℓ' = ℓ, hl ▸ S' = S := by
  have hl : ℓ' = ℓ := by
    have := congrArg (fun e => (splitHeader e).1) h
    simpa [encodeCSP, splitHeader_header_append] using this
  subst hl
  refine ⟨rfl, ?_⟩
  have h2 := List.append_cancel_left h
  rw [List.ofFn_inj] at h2
  ext c
  have := congrFun h2 (Fintype.equivFin _ c)
  simpa using this

/-- The target language of the `PCP` compression: encodings of satisfiable constraint sets. -/
def CSPWord (q : ℕ) (y : Word) : Prop :=
  ∃ (ℓ : ℕ) (S : Finset (Constraint q ℓ)), encodeCSP S = y ∧ CSPSat S

/-- An encoded constraint set lies in `CSPWord q` exactly when it is satisfiable. -/
theorem encodeCSP_mem_iff {q ℓ : ℕ} (S : Finset (Constraint q ℓ)) :
    CSPWord q (encodeCSP S) ↔ CSPSat S := by
  constructor
  · rintro ⟨ℓ', S', hS', hsat⟩
    obtain ⟨hl, hS⟩ := encodeCSP_inj hS'
    subst hl
    subst hS
    exact hsat
  · intro hsat
    exact ⟨ℓ, S, rfl, hsat⟩

/-- The `PCP` compression map: encode the constraint set induced on `x`. -/
noncomputable def pcpCompress {L : Word → Bool} {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : SuccinctPCP L wit q ℓ) (x : Word) : Word :=
  encodeCSP (constraintSet P x)

/-- **Succinct `PCP` ⇒ compression.** A succinct `PCP` is a compression of `(L, wit)` into
`CSPWord q` with size `ℓ w + 1 + ℓ(w)^q · 2^(2^q)`, independent of `|x|`. -/
theorem pcpCompress_isCompression {L : Word → Bool} {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ}
    (P : SuccinctPCP L wit q ℓ) :
    IsCompression L wit (CSPWord q) (pcpCompress P) (fun w => ℓ w + 1 + ℓ w ^ q * 2 ^ 2 ^ q) :=
  fun x => ⟨(encodeCSP_length _).le, (encodeCSP_mem_iff _).trans (sat_iff_cspSat P x).symm⟩

/-- A polynomial proof length `ℓ w ≤ c (w + 1)^k` gives a polynomial compression size. -/
theorem pcp_size_le_polyBound {ℓ : ℕ → ℕ} {c k : ℕ} (hℓ : ∀ w, ℓ w ≤ polyBound c k w) (q w : ℕ) :
    ℓ w + 1 + ℓ w ^ q * 2 ^ 2 ^ q ≤ polyBound (c + 1 + c ^ q * 2 ^ 2 ^ q) (k * (q + 1)) w := by
  unfold polyBound at hℓ ⊢
  have hb : 0 < w + 1 := Nat.succ_pos w
  set D := (w + 1) ^ (k * (q + 1)) with hD
  have hA : (w + 1) ^ k ≤ D := Nat.pow_le_pow_right hb (Nat.le_mul_of_pos_right k (Nat.succ_pos q))
  have hAq : ((w + 1) ^ k) ^ q ≤ D := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hb (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have h1 : 1 ≤ D := Nat.one_le_pow _ _ hb
  have hl := hℓ w
  have hlq : ℓ w ^ q ≤ c ^ q * ((w + 1) ^ k) ^ q := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hl q
  have e1 : ℓ w ≤ c * D := hl.trans (Nat.mul_le_mul_left c hA)
  have e2 : ℓ w ^ q * 2 ^ 2 ^ q ≤ c ^ q * 2 ^ 2 ^ q * D := by
    calc ℓ w ^ q * 2 ^ 2 ^ q ≤ c ^ q * ((w + 1) ^ k) ^ q * 2 ^ 2 ^ q :=
          Nat.mul_le_mul_right _ hlq
      _ ≤ c ^ q * D * 2 ^ 2 ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAq)
      _ = c ^ q * 2 ^ 2 ^ q * D := by ring
  calc ℓ w + 1 + ℓ w ^ q * 2 ^ 2 ^ q ≤ c * D + D + c ^ q * 2 ^ 2 ^ q * D := by omega
    _ = (c + 1 + c ^ q * 2 ^ 2 ^ q) * D := by ring

/-- **Theorem 3 (Fortnow–Santhanam, succinct `PCP`s).** A succinct `PCP` with polynomial proof
length `ℓ`, together with an `OR`-composition that does not increase the witness length, is an
`OR`-distillation of `L` into `CSPWord q` with polynomial output length. -/
theorem succinctPCP_orComposition_isORDistillation {L : Word → Bool} {wit : Word → ℕ} {q : ℕ}
    {ℓ : ℕ → ℕ} {c k : ℕ} (P : SuccinctPCP L wit q ℓ) (hκ : LengthBoundedParam wit)
    {g : Word → Word} (hg : IsORComposition L wit g (fun k => k))
    (hℓ : ∀ w, ℓ w ≤ polyBound c k w) :
    IsORDistillation L (CSPWord q) (fun e => pcpCompress P (g e))
      (polyBound (c + 1 + c ^ q * 2 ^ 2 ^ q) (k * (q + 1))) :=
  orComposition_compression_isORDistillation hκ hg
    ((pcpCompress_isCompression P).mono (pcp_size_le_polyBound hℓ q)) (polyBound_mono _ _)

/-- **Theorem 3, complexity form.** If moreover the composed map `e ↦ pcpCompress P (g e)` is
polynomial-time, then `L ∈ coNP/poly`. -/
theorem succinctPCP_implies_inCoNPPoly {L : Word → Bool} {wit : Word → ℕ} {q : ℕ}
    {ℓ : ℕ → ℕ} {c k : ℕ} (P : SuccinctPCP L wit q ℓ) (hκ : LengthBoundedParam wit)
    {g : Word → Word} (hg : IsORComposition L wit g (fun k => k))
    (hℓ : ∀ w, ℓ w ≤ polyBound c k w) (hpoly : BMPolyTimeFn (fun e => pcpCompress P (g e))) :
    InCoNPPoly L :=
  hasPolyORDistillation_implies_inCoNPPoly
    ⟨_, _, _, _, hpoly, succinctPCP_orComposition_isORDistillation P hκ hg hℓ⟩

/-- **Theorem 3 for `SAT`.** A polynomial-time succinct `PCP` for `SAT` with polynomial proof
length in the witness length, combined with a witness-preserving `OR`-composition, gives
`Σ₃ᵖ = Π₃ᵖ`. -/
theorem satWord_succinctPCP_sigma3_iff_pi3 {wit : Word → ℕ} {q : ℕ} {ℓ : ℕ → ℕ} {c k : ℕ}
    (P : SuccinctPCP SATCertificate.satWord wit q ℓ) (hκ : LengthBoundedParam wit)
    {g : Word → Word} (hg : IsORComposition SATCertificate.satWord wit g (fun k => k))
    (hℓ : ∀ w, ℓ w ≤ polyBound c k w) (hpoly : BMPolyTimeFn (fun e => pcpCompress P (g e)))
    (L : Word → Bool) :
    ClockedAlternationCore.InBM_Sigma3 L ↔ YapThirdLevelCollapseCore.InBM_Pi3 L :=
  YapThirdLevelCollapseCore.satWord_in_coNPPoly_implies_inBM_Sigma3_eq_inBM_Pi3
    (succinctPCP_implies_inCoNPPoly P hκ hg hℓ hpoly) L

/-- Information-theoretic form of Theorem 3: without any complexity assumption, a succinct `PCP`
with a witness-preserving `OR`-composition yields the `coNP/poly`-style certificate of
`orDistillation_coNPPoly_certificate` at every length. -/
theorem succinctPCP_coNPPoly_certificate {L : Word → Bool} {wit : Word → ℕ} {q : ℕ}
    {ℓ : ℕ → ℕ} {c k : ℕ} (P : SuccinctPCP L wit q ℓ) (hκ : LengthBoundedParam wit)
    {g : Word → Word} (hg : IsORComposition L wit g (fun k => k))
    (hℓ : ∀ w, ℓ w ≤ polyBound c k w) (n : ℕ) :
    ∃ ys : List Word, ys.length ≤ n + 1 ∧
      (∀ y ∈ ys, y.length ≤ polyBound (c + 1 + c ^ q * 2 ^ 2 ^ q) (k * (q + 1)) n) ∧
      ∀ x : Word, x.length = n →
        (L x = false ↔ ∃ zs : List Word, BlockTuple n zs ∧
          zs.length = polyBound (c + 1 + c ^ q * 2 ^ 2 ^ q) (k * (q + 1)) n + 1 ∧ x ∈ zs ∧
          pcpCompress P (g (tupleWord n zs)) ∈ ys) :=
  orDistillation_coNPPoly_certificate (succinctPCP_orComposition_isORDistillation P hκ hg hℓ) n

end PNP.FS11CoNPPolyCollapseAndPCPTheorem
