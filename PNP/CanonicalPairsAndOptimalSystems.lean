import PNP.DisjointNPPairsCore

/-!
# Canonical Disjoint NP Pairs of Proof Systems and Optimal Proof Systems

This module develops Razborov's canonical disjoint `NP` pair of a Cook–Reckhow proof system and its
functorial behavior under proof-size simulation, on top of the disjoint `NP` pair theory of
`PNP.DisjointNPPairsCore`:

1. **Polynomial-Time Witness Checking (`inBM_NP_of_polyCheck`):** any language whose members are
   exactly the words with a polynomially short witness accepted by a `CorePolyTimeFn` check lies in
   `UniversalMachineNKt.InBM_NP`, via the general Cook–Reckhow verifier theorem of
   `PNP.OptimalProofSystems`.
2. **Canonical Pairs (`canonicalPair`):** for a Cook–Reckhow verifier `V` (refuting unsatisfiable
   formulas), `canonSAT` collects pairs `⟨φ, pad⟩` with `φ` satisfiable, and `canonREF V` collects
   pairs `⟨φ, pad⟩` such that `φ` has a `V`-refutation of length at most `|pad|`. Soundness of `V`
   makes them disjoint, and both lie in `NP`.
3. **Functoriality (`optimalSimulates_implies_canonicalPair_reduces`):** if `U` simulates `V` with a
   polynomial blow-up in proof length (in particular if `U` p-simulates `V`), then the canonical
   pair of `V` reduces to that of `U` by a padding map.
4. **Completeness of Optimal Systems (`optimal_proofSystem_implies_complete_canonicalPair`):**
   the canonical pair of an optimal (or p-optimal) proof system is hardest among all canonical
   pairs, so weak automatizability (polynomial-time separability of the canonical pair) of an
   optimal system transfers to every proof system.
5. **GSSZ Universal Representation (`gssz_every_disjNP_equiv_canonicalPair`):** every disjoint
   `NP` pair reduces to the canonical pair of a concrete Cook–Reckhow verifier constructed from its
   Cook–Levin reduction and `truthTableVerifier`, and every non-trivial disjoint `NP` pair is
   `≤_m^pp`-equivalent to that canonical pair. Combined with Razborov's theorem, the canonical pair
   of any optimal proof system is `≤_m^pp`-complete for all of `DisjNP`.
-/

set_option autoImplicit false

namespace PNP.CanonicalPairsAndOptimalSystems

open PNP.BinaryMachine
open PNP.SATCertificate (satWord unary parseUnary parseUnary_sound parseUnary_append
  encodeBody encodeFormula decodeFormula decodeFormula_sound decodeFormula_encodeFormula
  encodeBody_length_ge_two satWord_encodeFormula satWord_malformed)
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord pairWord_length
  fstWord_pairWord sndWord_pairWord isPairWord_pairWord sndWord_length_le)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge
open PNP.DisjointNPPairsCore (DisjNPPair DisjNPReduces DisjNPEquiv Separates IsSeparableInP
  IsSeparableInPPoly IsSeparableInNPcoNP isSeparableInP_of_reduces isSeparableInPPoly_of_reduces
  isSeparableInNPcoNP_of_reduces disjNPReduces_trans)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Polynomial-Time Witness Checking -/

/-- **Witness-check criterion for `NP`:** if a `CorePolyTimeFn`-decidable relation `R` on
`pairProof x pf` is sound for `L` and every member of `L` has an `R`-witness of polynomial length,
then `L ∈ UniversalMachineNKt.InBM_NP`. -/
theorem inBM_NP_of_polyCheck {L : Word → Bool} (R : Word → Bool)
    (hR : CorePolyTimeFn (fun z => [R z])) (cw kw : Nat)
    (hsound : ∀ x pf : Word, R (pairProof x pf) = true → L x = true)
    (hcomplete : ∀ x : Word, L x = true →
      ∃ pf : Word, pf.length ≤ cw * (x.length + 1) ^ kw ∧ R (pairProof x pf) = true) :
    UniversalMachineNKt.InBM_NP L := by
  obtain ⟨p, c, k, hp⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  let V : ClockedVerifierFor L :=
    { prog := p
      c := c
      k := k
      total := fun z => ⟨R z, hp z⟩
      sound := fun x pf h => hsound x pf (by rw [hp] at h; exact Option.some.inj h)
      complete := fun x hx => by
        obtain ⟨pf, _, hr⟩ := hcomplete x hx
        exact ⟨pf, by rw [hp, hr]⟩ }
  refine (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mpr
    (exists_polyBounded_verifier_imp_inNP ⟨V, cw, kw, fun x hx => ?_⟩)
  obtain ⟨pf, hlen, hr⟩ := hcomplete x hx
  refine ⟨pf, hlen, (V.accepts_eq_true_iff x pf).mpr ?_⟩
  show BinaryMachine.evaluate p (pairProof x pf) (c * ((pairProof x pf).length + 1) ^ k) = some true
  rw [hp, hr]

/-- Clocked acceptance predicate of a Cook–Reckhow verifier on an arbitrary input word. -/
def accWord (V : CookReckhowVerifier) (w : Word) : Bool :=
  (BinaryMachine.evaluate V.prog w (V.c * (w.length + 1) ^ V.k) == some true)

/-- `accWord` on `pairProof x pf` is exactly `V.accepts x pf`. -/
theorem accWord_pairProof (V : CookReckhowVerifier) (x pf : Word) :
    accWord V (pairProof x pf) = V.accepts x pf := rfl

/-- The clocked acceptance predicate of any Cook–Reckhow verifier is polynomial-time. -/
theorem core_accWord (V : CookReckhowVerifier) : CorePolyTimeFn (fun w => [accWord V w]) := by
  refine (inBM_P_iff_corePolyTimeFn_singleton _).mp
    ((inBM_P_iff_satInP _).mpr ⟨V.prog, V.c, V.k, fun w => ?_⟩)
  obtain ⟨b, hb⟩ := V.total w
  simp only [accWord, hb]
  cases b <;> rfl

private theorem core_and {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) : CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

private theorem foldl_tail_eq_drop (a w : Word) :
    a.foldl (fun acc _ => acc.tail) w = w.drop a.length := by
  induction a generalizing w with
  | nil => rfl
  | cons _ t ih =>
      rw [List.foldl_cons, ih]
      cases w with
      | nil => simp
      | cons _ tl => rfl

private theorem core_dropFstFromSnd : CorePolyTimeFn (fun z : Word =>
    (fstWord z).foldl (fun acc _ => acc.tail) (true :: sndWord z)) := by
  have hstep : CorePolyTimeFn (fun p => (fstWord (sndWord p)).tail) :=
    core_tailW_of (core_fst_of core_snd)
  refine core_loopBits_bounded core_fst (core_consBit_of core_snd true) hstep
    (fun u acc => acc.length ≤ 1 * (u.length + 1) ^ 1) 1 1 (fun u => ?_)
    (fun u _ acc hacc => ⟨hacc, ?_⟩)
  · have := sndWord_length_le u
    simp only [List.length_cons, Nat.pow_one, Nat.one_mul]
    omega
  · exact le_trans (by cases acc <;> simp) hacc

/-- The length comparison `|fstWord z| ≤ |sndWord z|` is polynomial-time. -/
theorem core_lenLe : CorePolyTimeFn (fun z : Word =>
    [decide ((fstWord z).length ≤ (sndWord z).length)]) := by
  refine (core_iteBool (core_isNil_of core_dropFstFromSnd) (core_const [false])
    (core_const [true])).of_eq fun z => ?_
  rw [foldl_tail_eq_drop]
  by_cases h : (fstWord z).length ≤ (sndWord z).length
  · have hne : (true :: sndWord z).drop (fstWord z).length ≠ [] := fun h0 => by
      have hl := congrArg List.length h0
      rw [List.length_drop, List.length_cons] at hl
      simp only [List.length_nil] at hl
      omega
    simp [List.isEmpty_iff, hne, h]
  · have he : (true :: sndWord z).drop (fstWord z).length = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_drop, List.length_cons]; omega)
    simp [he, h]

/-! ## Section 2: Bounded Word Enumeration -/

/-- All binary words of length at most `n`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | n + 1 => [] :: (wordsUpTo n).flatMap (fun w => [false :: w, true :: w])

/-- `w ∈ wordsUpTo n` iff `|w| ≤ n`. -/
theorem mem_wordsUpTo : ∀ (n : Nat) (w : Word), w ∈ wordsUpTo n ↔ w.length ≤ n
  | 0, w => by cases w <;> simp [wordsUpTo]
  | n + 1, w => by
      cases w with
      | nil => simp [wordsUpTo]
      | cons b t =>
          have ih := mem_wordsUpTo n t
          simp only [wordsUpTo, List.mem_cons, List.mem_flatMap, List.length_cons]
          constructor
          · rintro (h | ⟨u, hu, hmem⟩)
            · cases h
            · simp only [List.not_mem_nil, or_false] at hmem
              have hu' := (mem_wordsUpTo n u).mp hu
              rcases hmem with h | h <;>
                · injection h with _ h2
                  rw [h2]
                  exact Nat.succ_le_succ hu'
          · intro hlen
            refine Or.inr ⟨t, ih.mpr (Nat.le_of_succ_le_succ hlen), ?_⟩
            cases b <;> simp

/-! ## Section 3: Canonical Disjoint NP Pairs -/

/-- Satisfiable half of the canonical pair: well-formed pairs `⟨φ, pad⟩` with `φ` satisfiable. -/
def canonSAT (z : Word) : Bool := isPairWord z && satWord (fstWord z)

/-- Refutation half of the canonical pair of `V`: well-formed pairs `⟨φ, pad⟩` such that `φ` has a
`V`-proof of length at most `|pad|`. -/
def canonREF (V : CookReckhowVerifier) (z : Word) : Bool :=
  isPairWord z && (wordsUpTo (sndWord z).length).any (fun π => V.accepts (fstWord z) π)

/-- Characterization of `canonREF`. -/
theorem canonREF_eq_true_iff (V : CookReckhowVerifier) (z : Word) :
    canonREF V z = true ↔ isPairWord z = true ∧
      ∃ π : Word, π.length ≤ (sndWord z).length ∧ V.accepts (fstWord z) π = true := by
  simp only [canonREF, Bool.and_eq_true, List.any_eq_true, mem_wordsUpTo]

private theorem pairWord_of_isPairWord {z : Word} (h : isPairWord z = true) :
    pairWord (fstWord z) (sndWord z) = z :=
  beq_iff_eq.mp h

private theorem core_isPairWord : CorePolyTimeFn (fun u : Word => [isPairWord u]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord

/-- `canonSAT ∈ NP`, by a direct reduction to `SATCertificate.satWord`. -/
theorem inBM_NP_canonSAT : UniversalMachineNKt.InBM_NP canonSAT := by
  refine inBM_NP_of_corePolyTimeReduces (fun z => if isPairWord z then fstWord z else [])
    (core_iteBool core_isPairWord core_fst (core_const [])) (fun z => ?_)
    UniversalMachineNKt.inBM_NP_satWord
  cases h : isPairWord z
  · simp [canonSAT, h]; rfl
  · simp [canonSAT, h]

private def refCheck (V : CookReckhowVerifier) (w : Word) : Bool :=
  isPairWord w && isPairWord (fstWord w) &&
    decide ((sndWord w).length ≤ (sndWord (fstWord w)).length) &&
    accWord V (pairWord (fstWord (fstWord w)) (sndWord w))

private theorem core_refCheck (V : CookReckhowVerifier) :
    CorePolyTimeFn (fun w => [refCheck V w]) := by
  have h2 : CorePolyTimeFn (fun w : Word => [isPairWord (fstWord w)]) :=
    core_comp core_isPairWord core_fst
  have h3 : CorePolyTimeFn (fun w : Word =>
      [decide ((sndWord w).length ≤ (sndWord (fstWord w)).length)]) :=
    (core_comp core_lenLe (core_pair core_snd (core_snd_of core_fst))).of_eq fun w => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have h4 : CorePolyTimeFn (fun w : Word => [accWord V (pairWord (fstWord (fstWord w)) (sndWord w))]) :=
    core_comp (core_accWord V) (core_pair (core_fst_of core_fst) core_snd)
  exact core_and (core_and (core_and core_isPairWord h2) h3) h4

/-- `canonREF V ∈ NP` for every Cook–Reckhow verifier `V`. -/
theorem inBM_NP_canonREF (V : CookReckhowVerifier) : UniversalMachineNKt.InBM_NP (canonREF V) := by
  refine inBM_NP_of_polyCheck (refCheck V) (core_refCheck V) 1 1 (fun z pf h => ?_) (fun z hz => ?_)
  · rw [← pairWord_eq_pairProof] at h
    simp only [refCheck, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨_, hp⟩, hlen⟩, hacc⟩ := h
    exact (canonREF_eq_true_iff V z).mpr ⟨hp, pf, hlen, hacc⟩
  · obtain ⟨hp, π, hπ, hacc⟩ := (canonREF_eq_true_iff V z).mp hz
    refine ⟨π, ?_, ?_⟩
    · have := sndWord_length_le z
      simp only [Nat.pow_one, Nat.one_mul]
      omega
    · rw [← pairWord_eq_pairProof]
      simp only [refCheck, fstWord_pairWord, sndWord_pairWord, isPairWord_pairWord, hp,
        Bool.true_and, hπ, decide_true]
      exact hacc

/-- Soundness of `V` makes `canonSAT` and `canonREF V` disjoint. -/
theorem canonSAT_canonREF_disjoint (V : CookReckhowVerifier) (z : Word)
    (h0 : canonSAT z = true) : canonREF V z = false := by
  cases h1 : canonREF V z with
  | false => rfl
  | true =>
      obtain ⟨_, π, _, hacc⟩ := (canonREF_eq_true_iff V z).mp h1
      have hs := CookReckhowVerifier.sound_unsat V hacc
      simp [canonSAT, hs] at h0

/-- **Razborov's canonical disjoint `NP` pair** `(SAT*, REF_V)` of a Cook–Reckhow verifier. -/
def canonicalPair (V : CookReckhowVerifier) : DisjNPPair where
  L₀ := canonSAT
  L₁ := canonREF V
  np₀ := inBM_NP_canonSAT
  np₁ := inBM_NP_canonREF V
  disjoint := canonSAT_canonREF_disjoint V

/-! ## Section 4: Functoriality Under Simulation -/

/-- Length bound for `⟨φ, π⟩` against the padded pair `z = ⟨φ, pad⟩` with `|π| ≤ |pad|`. -/
private theorem canon_len_bound {z π : Word} (hp : isPairWord z = true)
    (hπ : π.length ≤ (sndWord z).length) :
    (fstWord z).length + π.length + 1 ≤ z.length + 1 := by
  have hzl : z.length = 2 * (fstWord z).length + (sndWord z).length + 1 := by
    calc z.length = (pairWord (fstWord z) (sndWord z)).length := by rw [pairWord_of_isPairWord hp]
      _ = 2 * (fstWord z).length + (sndWord z).length + 1 := pairWord_length _ _
  omega

/-- **Functoriality:** if `U` simulates `V` with polynomial proof-length blow-up, then the canonical
pair of `V` reduces to the canonical pair of `U` by a polynomial padding map. -/
theorem optimalSimulates_implies_canonicalPair_reduces {U V : CookReckhowVerifier}
    (h : optimalSimulates U V) : DisjNPReduces (canonicalPair V) (canonicalPair U) := by
  obtain ⟨c, k, hsim⟩ := h
  refine ⟨fun z => pairWord (fstWord z) (List.replicate (c * (z.length + 1) ^ k) true),
    core_pair core_fst (core_polyBudget c k), fun z hz => ?_, fun z hz => ?_⟩
  · change canonSAT z = true at hz
    change canonSAT _ = true
    simp only [canonSAT, Bool.and_eq_true] at hz ⊢
    exact ⟨isPairWord_pairWord _ _, by rw [fstWord_pairWord]; exact hz.2⟩
  · obtain ⟨hp, π, hπ, hacc⟩ := (canonREF_eq_true_iff V z).mp hz
    obtain ⟨π', hπ', hacc'⟩ := hsim _ _ hacc
    refine (canonREF_eq_true_iff U _).mpr ⟨isPairWord_pairWord _ _, π', ?_, ?_⟩
    · rw [sndWord_pairWord, List.length_replicate]
      exact le_trans hπ' (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (canon_len_bound hp hπ) k))
    · rw [fstWord_pairWord]
      exact hacc'

/-- p-simulation implies reduction of canonical pairs. -/
theorem pSimulates_implies_canonicalPair_reduces {U V : CookReckhowVerifier}
    (h : pSimulates U V) : DisjNPReduces (canonicalPair V) (canonicalPair U) :=
  optimalSimulates_implies_canonicalPair_reduces (pSimulates_imp_optimalSimulates h)

/-- Every verifier's canonical pair reduces to itself (reflexivity of simulation). -/
theorem canonicalPair_reduces_self (V : CookReckhowVerifier) :
    DisjNPReduces (canonicalPair V) (canonicalPair V) :=
  PNP.DisjointNPPairsCore.disjNPReduces_refl _

/-! ## Section 5: Optimal Proof Systems Have Complete Canonical Pairs -/

/-- **Razborov:** the canonical pair of an optimal proof system is complete among canonical pairs. -/
theorem optimal_proofSystem_implies_complete_canonicalPair {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) (V : CookReckhowVerifier) :
    DisjNPReduces (canonicalPair V) (canonicalPair U) :=
  optimalSimulates_implies_canonicalPair_reduces (hU V)

/-- The canonical pair of a p-optimal proof system is complete among canonical pairs. -/
theorem pOptimal_proofSystem_implies_complete_canonicalPair {U : CookReckhowVerifier}
    (hU : IsPOptimalProofSystem U) (V : CookReckhowVerifier) :
    DisjNPReduces (canonicalPair V) (canonicalPair U) :=
  optimal_proofSystem_implies_complete_canonicalPair (isPOptimal_imp_isOptimal hU) V

/-- Weak automatizability: the canonical pair of `V` is polynomial-time separable. -/
def IsWeaklyAutomatizable (V : CookReckhowVerifier) : Prop :=
  IsSeparableInP (canonicalPair V)

/-- Weak automatizability transfers downward along proof-size simulation. -/
theorem isWeaklyAutomatizable_of_optimalSimulates {U V : CookReckhowVerifier}
    (h : optimalSimulates U V) (hU : IsWeaklyAutomatizable U) : IsWeaklyAutomatizable V :=
  isSeparableInP_of_reduces (optimalSimulates_implies_canonicalPair_reduces h) hU

/-- If an optimal proof system is weakly automatizable, so is every proof system. -/
theorem optimal_weaklyAutomatizable_implies_all {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) (hW : IsWeaklyAutomatizable U) (V : CookReckhowVerifier) :
    IsWeaklyAutomatizable V :=
  isWeaklyAutomatizable_of_optimalSimulates (hU V) hW

/-- Non-uniform separability of the canonical pair (a feasible-interpolation-style property). -/
def HasPPolyCanonicalSeparator (V : CookReckhowVerifier) : Prop :=
  IsSeparableInPPoly (canonicalPair V)

/-- Non-uniform canonical separators transfer downward along proof-size simulation. -/
theorem hasPPolyCanonicalSeparator_of_optimalSimulates {U V : CookReckhowVerifier}
    (h : optimalSimulates U V) (hU : HasPPolyCanonicalSeparator U) : HasPPolyCanonicalSeparator V :=
  isSeparableInPPoly_of_reduces (optimalSimulates_implies_canonicalPair_reduces h) hU

/-- If an optimal proof system has a non-uniform canonical separator, so does every proof system. -/
theorem optimal_ppolySeparator_implies_all {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) (hS : HasPPolyCanonicalSeparator U) (V : CookReckhowVerifier) :
    HasPPolyCanonicalSeparator V :=
  hasPPolyCanonicalSeparator_of_optimalSimulates (hU V) hS

/-- `NP ∩ coNP` separability of canonical pairs transfers downward along simulation. -/
theorem canonical_npconp_separable_of_optimalSimulates {U V : CookReckhowVerifier}
    (h : optimalSimulates U V) (hU : IsSeparableInNPcoNP (canonicalPair U)) :
    IsSeparableInNPcoNP (canonicalPair V) :=
  isSeparableInNPcoNP_of_reduces (optimalSimulates_implies_canonicalPair_reduces h) hU

/-- Weak automatizability is weaker than non-uniform canonical separability. -/
theorem hasPPolyCanonicalSeparator_of_weaklyAutomatizable {V : CookReckhowVerifier}
    (h : IsWeaklyAutomatizable V) : HasPPolyCanonicalSeparator V :=
  PNP.DisjointNPPairsCore.isSeparableInPPoly_of_isSeparableInP h

/-- If `P = NP`, every proof system is weakly automatizable. -/
theorem p_eq_np_implies_weaklyAutomatizable
    (hPNP : ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L)
    (V : CookReckhowVerifier) : IsWeaklyAutomatizable V :=
  PNP.DisjointNPPairsCore.p_eq_np_implies_all_disjNP_separable hPNP _

/-! ## Section 6: Invertible SAT-Preserving Formula Padding -/

private def tagFalse : Word := [true, false, false, true, false, false]
private def tagTrue : Word := [false, true, false, true]
private def tagEnd : Word := [true, false, false, true, false, true, false, true, false, false]

private def encodeTagBits : Word → Word
  | [] => []
  | false :: t => tagFalse ++ encodeTagBits t
  | true :: t => tagTrue ++ encodeTagBits t

private def encodeTagPrefix (x : Word) : Word :=
  encodeTagBits x ++ tagEnd

/-- Wraps a `Formula n` with truth-preserving prefix gadgets encoding the binary tag `x`. -/
def padFormula {n : Nat} : Word → FiniteSearch.Formula n → FiniteSearch.Formula n
  | [], g => .conj (.neg (.neg (.neg .falsum))) g
  | false :: t, g => .conj (.neg .falsum) (padFormula t g)
  | true :: t, g => .neg (.neg (padFormula t g))

private theorem padFormula_eval {n : Nat} (x : Word) (g : FiniteSearch.Formula n)
    (a : Fin n → Bool) : (padFormula x g).eval a = g.eval a := by
  induction x with
  | nil => simp [padFormula, FiniteSearch.Formula.eval]
  | cons b t ih => cases b <;> simp [padFormula, FiniteSearch.Formula.eval, ih]

private theorem padFormula_sat {n : Nat} (x : Word) (g : FiniteSearch.Formula n) :
    FiniteSearch.sat (padFormula x g) = FiniteSearch.sat g := by
  have hiff : FiniteSearch.Satisfiable (padFormula x g) ↔ FiniteSearch.Satisfiable g := by
    constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨a, by simpa [padFormula_eval] using ha⟩
  cases h1 : FiniteSearch.sat (padFormula x g) <;> cases h2 : FiniteSearch.sat g
  · rfl
  · exfalso
    have hsat := hiff.mpr ((FiniteSearch.sat_iff_satisfiable g).mp h2)
    rw [(FiniteSearch.sat_iff_satisfiable _).mpr hsat] at h1; cases h1
  · exfalso
    have hsat := hiff.mp ((FiniteSearch.sat_iff_satisfiable _).mp h1)
    rw [(FiniteSearch.sat_iff_satisfiable _).mpr hsat] at h2; cases h2
  · rfl

private theorem encodeBody_padFormula {n : Nat} (x : Word) (g : FiniteSearch.Formula n) :
    encodeBody (padFormula x g) = encodeTagPrefix x ++ encodeBody g := by
  induction x with
  | nil => rfl
  | cons b t ih =>
      cases b
      · simp only [padFormula, encodeBody, encodeTagPrefix, encodeTagBits, tagFalse,
          List.append_assoc] at ih ⊢
        rw [ih]; rfl
      · simp only [padFormula, encodeBody, encodeTagPrefix, encodeTagBits, tagTrue,
          List.append_assoc] at ih ⊢
        rw [ih]; rfl

private theorem encodeBody_eq_encodeTagPrefix_append {n : Nat} :
    ∀ (x body : Word) (h : FiniteSearch.Formula n),
      encodeBody h = encodeTagPrefix x ++ body →
      ∃ g : FiniteSearch.Formula n, h = padFormula x g ∧ body = encodeBody g
  | [], body, h, heq => by
      cases h with
      | falsum => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagEnd] at heq
      | neg _ => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagEnd] at heq
      | var _ => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagEnd] at heq
      | conj h1 h2 =>
          simp only [encodeBody, encodeTagPrefix, encodeTagBits, tagEnd, List.nil_append,
            List.cons_append, List.cons.injEq, true_and] at heq
          cases h1 with
          | falsum => simp [encodeBody] at heq
          | conj _ _ => simp [encodeBody] at heq
          | var _ => simp [encodeBody] at heq
          | neg h1a =>
              simp only [encodeBody, List.cons_append, List.cons.injEq, true_and] at heq
              cases h1a with
              | falsum => simp [encodeBody] at heq
              | conj _ _ => simp [encodeBody] at heq
              | var _ => simp [encodeBody] at heq
              | neg h1b =>
                  simp only [encodeBody, List.cons_append] at heq
                  cases h1b with
                  | falsum => simp [encodeBody] at heq
                  | conj _ _ => simp [encodeBody] at heq
                  | var _ => simp [encodeBody] at heq
                  | neg h1c =>
                      simp only [encodeBody, List.cons_append] at heq
                      cases h1c with
                      | neg _ => simp [encodeBody] at heq
                      | conj _ _ => simp [encodeBody] at heq
                      | var _ => simp [encodeBody] at heq
                      | falsum =>
                          simp only [encodeBody, List.cons_append, List.nil_append,
                            List.cons.injEq, true_and] at heq
                          exact ⟨h2, rfl, heq.symm⟩
  | false :: t, body, h, heq => by
      cases h with
      | falsum => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagFalse] at heq
      | neg _ => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagFalse] at heq
      | var _ => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagFalse] at heq
      | conj h1 h2 =>
          simp only [encodeBody, encodeTagPrefix, encodeTagBits, tagFalse, List.cons_append,
            List.cons.injEq, true_and] at heq
          cases h1 with
          | falsum => simp [encodeBody] at heq
          | conj _ _ => simp [encodeBody] at heq
          | var _ => simp [encodeBody] at heq
          | neg h1a =>
              simp only [encodeBody, List.cons_append] at heq
              cases h1a with
              | neg _ => simp [encodeBody] at heq
              | conj _ _ => simp [encodeBody] at heq
              | var _ => simp [encodeBody] at heq
              | falsum =>
                  simp only [encodeBody, List.cons_append, List.nil_append, List.cons.injEq,
                    true_and] at heq
                  obtain ⟨g, rfl, rfl⟩ := encodeBody_eq_encodeTagPrefix_append t body h2 heq
                  exact ⟨g, rfl, rfl⟩
  | true :: t, body, h, heq => by
      cases h with
      | falsum => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagTrue] at heq
      | conj _ _ => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagTrue] at heq
      | var _ => simp [encodeBody, encodeTagPrefix, encodeTagBits, tagTrue] at heq
      | neg h1 =>
          simp only [encodeBody, encodeTagPrefix, encodeTagBits, tagTrue, List.cons_append,
            List.cons.injEq, true_and] at heq
          cases h1 with
          | falsum => simp [encodeBody] at heq
          | conj _ _ => simp [encodeBody] at heq
          | var _ => simp [encodeBody] at heq
          | neg h2 =>
              simp only [encodeBody, List.cons_append, List.nil_append, List.cons.injEq,
                true_and] at heq
              have heq' : encodeBody h2 = encodeTagPrefix t ++ body := by
                simpa only [encodeTagPrefix, List.append_assoc] using heq
              obtain ⟨g, rfl, rfl⟩ := encodeBody_eq_encodeTagPrefix_append t body h2 heq'
              exact ⟨g, rfl, rfl⟩

private theorem parseUnary_none_eq_replicate_true :
    ∀ φ : Word, parseUnary φ = none → φ = List.replicate φ.length true
  | [], _ => rfl
  | false :: _, h => by simp [parseUnary] at h
  | true :: t, h => by
      have ht : parseUnary t = none := by
        rcases hp : parseUnary t with _ | ⟨_, _⟩
        · rfl
        · simp [parseUnary, hp] at h
      have ih := parseUnary_none_eq_replicate_true t ht
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons true) ih

private def splitUnaryStep (acc : Word) : Word :=
  let done := (fstWord acc).headD false
  let ones := fstWord (sndWord acc)
  let rem := sndWord (sndWord acc)
  if done || rem.isEmpty then acc
  else if rem.headD false then pairWord [false] (pairWord (true :: ones) rem.tail)
  else pairWord [true] (pairWord ones rem.tail)

private def splitUnaryState (φ : Word) : Word :=
  φ.foldl (fun acc _ => splitUnaryStep acc) (pairWord [false] (pairWord [] φ))

private def splitUnaryOnes (φ : Word) : Word := fstWord (sndWord (splitUnaryState φ))

private def splitUnaryBody (φ : Word) : Word := sndWord (sndWord (splitUnaryState φ))

private theorem splitUnary_fold_done (d ones rem : Word) :
    d.foldl (fun acc _ => splitUnaryStep acc) (pairWord [true] (pairWord ones rem)) =
      pairWord [true] (pairWord ones rem) := by
  induction d with
  | nil => rfl
  | cons _ t ih =>
      rw [List.foldl_cons]
      have hst : splitUnaryStep (pairWord [true] (pairWord ones rem)) =
          pairWord [true] (pairWord ones rem) := by
        simp [splitUnaryStep, fstWord_pairWord, sndWord_pairWord]
      rw [hst]; exact ih

private theorem splitUnary_fold_ones :
    ∀ (d ones rest : Word),
      d.foldl (fun acc _ => splitUnaryStep acc)
        (pairWord [false] (pairWord ones (List.replicate d.length true ++ rest))) =
      pairWord [false] (pairWord (List.replicate d.length true ++ ones) rest)
  | [], ones, rest => rfl
  | _ :: t, ones, rest => by
      rw [List.foldl_cons, List.length_cons, List.replicate_succ, List.cons_append]
      have hst : splitUnaryStep
          (pairWord [false] (pairWord ones (true :: (List.replicate t.length true ++ rest)))) =
          pairWord [false] (pairWord (true :: ones) (List.replicate t.length true ++ rest)) := by
        simp [splitUnaryStep, fstWord_pairWord, sndWord_pairWord]
      rw [hst, splitUnary_fold_ones t (true :: ones) rest]
      have hrep : List.replicate t.length true ++ (true :: ones) =
          (true :: List.replicate t.length true) ++ ones := by
        calc List.replicate t.length true ++ (true :: ones)
            = (List.replicate t.length true ++ [true]) ++ ones := by simp [List.append_assoc]
          _ = (true :: List.replicate t.length true) ++ ones := by
                rw [← List.replicate_succ', List.replicate_succ]
          _ = _ := rfl
      rw [hrep]

private theorem splitUnaryState_unary_append (n : Nat) (body : Word) :
    splitUnaryState (unary n ++ body) = pairWord [true] (pairWord (List.replicate n true) body) := by
  unfold splitUnaryState unary
  rw [List.append_assoc, List.foldl_append]
  have h1 := splitUnary_fold_ones (List.replicate n true) [] ([false] ++ body)
  simp only [List.length_replicate, List.append_nil] at h1
  rw [h1, List.singleton_append, List.foldl_cons]
  have h2 : splitUnaryStep (pairWord [false] (pairWord (List.replicate n true) (false :: body))) =
      pairWord [true] (pairWord (List.replicate n true) body) := by
    simp [splitUnaryStep, fstWord_pairWord, sndWord_pairWord]
  rw [h2, splitUnary_fold_done]

private theorem splitUnaryState_replicate_true (n : Nat) :
    splitUnaryState (List.replicate n true) =
      pairWord [false] (pairWord (List.replicate n true) []) := by
  unfold splitUnaryState
  have h1 := splitUnary_fold_ones (List.replicate n true) [] []
  simpa only [List.length_replicate, List.append_nil] using h1

private theorem splitUnaryOnes_unary_append (n : Nat) (body : Word) :
    splitUnaryOnes (unary n ++ body) = List.replicate n true := by
  simp [splitUnaryOnes, splitUnaryState_unary_append, fstWord_pairWord, sndWord_pairWord]

private theorem splitUnaryBody_unary_append (n : Nat) (body : Word) :
    splitUnaryBody (unary n ++ body) = body := by
  simp [splitUnaryBody, splitUnaryState_unary_append, sndWord_pairWord]

/-- Word-level invertible SAT-preserving formula padding: embeds `x` into `φ` via prefix gadgets
after the leading unary arity header. -/
def padFormulaWord (φ x : Word) : Word :=
  splitUnaryOnes φ ++ [false] ++ encodeTagPrefix x ++ splitUnaryBody φ

/-- `padFormulaWord` preserves `satWord` on every word `φ` and tag `x`. -/
theorem satWord_padFormulaWord (φ x : Word) : satWord (padFormulaWord φ x) = satWord φ := by
  rcases hdec : decodeFormula φ with _ | ⟨n, g⟩
  · rw [satWord_malformed hdec]
    refine satWord_malformed ?_
    cases hdp : decodeFormula (padFormulaWord φ x) with
    | none => rfl
    | some p =>
        exfalso
        rcases p with ⟨m, h⟩
        have hs := decodeFormula_sound hdp
        rcases hp : parseUnary φ with _ | ⟨k, body⟩
        · have hrep := parseUnary_none_eq_replicate_true φ hp
          have hones : splitUnaryOnes φ = List.replicate φ.length true := by
            conv_lhs => rw [hrep]
            simp [splitUnaryOnes, splitUnaryState_replicate_true, fstWord_pairWord,
              sndWord_pairWord]
          have hbody : splitUnaryBody φ = [] := by
            conv_lhs => rw [hrep]
            simp [splitUnaryBody, splitUnaryState_replicate_true, sndWord_pairWord]
          simp only [padFormulaWord, hones, hbody, List.append_nil] at hs
          change unary φ.length ++ encodeTagPrefix x = unary m ++ encodeBody h at hs
          have hpu := congrArg parseUnary hs
          simp only [parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hpu
          rcases hpu with ⟨rfl, hbod⟩
          obtain ⟨g, _, hnil⟩ := encodeBody_eq_encodeTagPrefix_append x [] h (by simpa using hbod.symm)
          have hge := encodeBody_length_ge_two g
          rw [← hnil] at hge; simp at hge
        · have hφ := parseUnary_sound hp
          have hones : splitUnaryOnes φ = List.replicate k true := by
            rw [hφ]; exact splitUnaryOnes_unary_append k body
          have hbody : splitUnaryBody φ = body := by
            rw [hφ]; exact splitUnaryBody_unary_append k body
          simp only [padFormulaWord, hones, hbody] at hs
          have hs' : unary k ++ (encodeTagPrefix x ++ body) = unary m ++ encodeBody h := by
            simpa only [unary, encodeFormula, List.append_assoc] using hs
          have hpu := congrArg parseUnary hs'
          simp only [parseUnary_append, Option.some.injEq, Prod.mk.injEq] at hpu
          rcases hpu with ⟨rfl, hbod⟩
          obtain ⟨g, _, rfl⟩ := encodeBody_eq_encodeTagPrefix_append x body h hbod.symm
          have hvalid : decodeFormula φ = some ⟨k, g⟩ := by
            rw [hφ]; exact decodeFormula_encodeFormula g
          rw [hvalid] at hdec; cases hdec
  · have hφ := decodeFormula_sound hdec
    have hpad : padFormulaWord φ x = encodeFormula (padFormula x g) := by
      rw [hφ]
      simp only [padFormulaWord, encodeFormula, splitUnaryOnes_unary_append,
        splitUnaryBody_unary_append, encodeBody_padFormula]
      simp only [unary, List.append_assoc]
    rw [hpad, satWord_encodeFormula, hφ, satWord_encodeFormula, padFormula_sat]

private def headBitW (w : Word) : Word :=
  match w with | [] => [] | b :: _ => [b]

private def take4W (w : Word) : Word :=
  headBitW w ++ headBitW w.tail ++ headBitW w.tail.tail ++ headBitW w.tail.tail.tail

private def take6W (w : Word) : Word :=
  take4W w ++ headBitW w.tail.tail.tail.tail ++ headBitW w.tail.tail.tail.tail.tail

private def unpadStep (acc : Word) : Word :=
  let done := (fstWord acc).headD false
  let out := fstWord (sndWord acc)
  let rem := sndWord (sndWord acc)
  if done || rem.isEmpty then acc
  else if take4W rem == tagTrue then
    pairWord [false] (pairWord (out ++ [true]) rem.tail.tail.tail.tail)
  else if take6W rem == tagFalse then
    pairWord [false] (pairWord (out ++ [false]) rem.tail.tail.tail.tail.tail.tail)
  else
    pairWord [true] (pairWord out rem)

private def unpadLoopState (rest : Word) : Word :=
  rest.foldl (fun acc _ => unpadStep acc) (pairWord [false] (pairWord [] rest))

/-- Recovers the embedded tag word `x` from a padded formula `padFormulaWord φ x`. -/
def unpadX (ψ : Word) : Word :=
  fstWord (sndWord (unpadLoopState (splitUnaryBody ψ)))

private theorem unpad_fold_done (d out rem : Word) :
    d.foldl (fun acc _ => unpadStep acc) (pairWord [true] (pairWord out rem)) =
      pairWord [true] (pairWord out rem) := by
  induction d with
  | nil => rfl
  | cons _ t ih =>
      rw [List.foldl_cons]
      have hst : unpadStep (pairWord [true] (pairWord out rem)) =
          pairWord [true] (pairWord out rem) := by
        simp [unpadStep, fstWord_pairWord, sndWord_pairWord]
      rw [hst]; exact ih

private theorem unpad_fold_bits :
    ∀ (d x out tail : Word), d.length = x.length →
      d.foldl (fun acc _ => unpadStep acc)
        (pairWord [false] (pairWord out (encodeTagBits x ++ tagEnd ++ tail))) =
      pairWord [false] (pairWord (out ++ x) (tagEnd ++ tail))
  | [], [], out, tail, _ => by simp [encodeTagBits]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: dt, b :: xt, out, tail, h => by
      have hlen : dt.length = xt.length := by simpa using h
      rw [List.foldl_cons]
      cases b with
      | false =>
          have hst : unpadStep
              (pairWord [false] (pairWord out (encodeTagBits (false :: xt) ++ tagEnd ++ tail))) =
              pairWord [false]
                (pairWord (out ++ [false]) (encodeTagBits xt ++ tagEnd ++ tail)) := by
            simp [unpadStep, encodeTagBits, tagFalse, tagTrue, take4W, take6W, headBitW,
              fstWord_pairWord, sndWord_pairWord]
          rw [hst, unpad_fold_bits dt xt (out ++ [false]) tail hlen]
          simp [List.append_assoc]
      | true =>
          have hst : unpadStep
              (pairWord [false] (pairWord out (encodeTagBits (true :: xt) ++ tagEnd ++ tail))) =
              pairWord [false]
                (pairWord (out ++ [true]) (encodeTagBits xt ++ tagEnd ++ tail)) := by
            simp [unpadStep, encodeTagBits, tagTrue, take4W, headBitW,
              fstWord_pairWord, sndWord_pairWord]
          rw [hst, unpad_fold_bits dt xt (out ++ [true]) tail hlen]
          simp [List.append_assoc]

private theorem encodeTagBits_length_ge (x : Word) : 4 * x.length ≤ (encodeTagBits x).length := by
  induction x with
  | nil => simp [encodeTagBits]
  | cons b t ih =>
      cases b <;> simp [encodeTagBits, tagFalse, tagTrue] <;> omega

private theorem unpadLoopState_tag (x body : Word) :
    fstWord (sndWord (unpadLoopState (encodeTagPrefix x ++ body))) = x := by
  set rest := encodeTagPrefix x ++ body
  have hge : x.length + 1 ≤ rest.length := by
    have h4 := encodeTagBits_length_ge x
    simp only [rest, encodeTagPrefix, List.length_append, tagEnd, List.length_cons, List.length_nil]
    omega
  have hsplit : rest = rest.take x.length ++ rest.drop x.length :=
    (List.take_append_drop x.length rest).symm
  have htake_len : (rest.take x.length).length = x.length := by
    rw [List.length_take]; omega
  have hdrop_ne : rest.drop x.length ≠ [] := by
    intro h0
    have hl := congrArg List.length h0
    rw [List.length_drop, List.length_nil] at hl
    omega
  rcases hdrop : rest.drop x.length with _ | ⟨b0, dt⟩
  · exact absurd hdrop hdrop_ne
  · unfold unpadLoopState
    conv_lhs =>
      arg 1; arg 1; arg 3
      rw [hsplit, hdrop]
    rw [List.foldl_append]
    have h1 := unpad_fold_bits (rest.take x.length) x [] body htake_len
    simp only [List.nil_append] at h1
    change fstWord (sndWord
      ((b0 :: dt).foldl (fun acc _ => unpadStep acc)
        ((rest.take x.length).foldl (fun acc _ => unpadStep acc)
          (pairWord [false] (pairWord [] ((encodeTagBits x ++ tagEnd) ++ body)))))) = x
    rw [h1, List.foldl_cons]
    have hst : unpadStep (pairWord [false] (pairWord x (tagEnd ++ body))) =
        pairWord [true] (pairWord x (tagEnd ++ body)) := by
      simp [unpadStep, tagEnd, tagTrue, tagFalse, take4W, take6W, headBitW,
        fstWord_pairWord, sndWord_pairWord]
    rw [hst, unpad_fold_done, sndWord_pairWord, fstWord_pairWord]

/-- Left-inverse property: `unpadX` always recovers `x` from `padFormulaWord φ x`. -/
theorem unpadX_padFormulaWord (φ x : Word) : unpadX (padFormulaWord φ x) = x := by
  unfold unpadX padFormulaWord
  have hones_rep : ∃ k, splitUnaryOnes φ = List.replicate k true := by
    rcases hp : parseUnary φ with _ | ⟨k, body⟩
    · refine ⟨φ.length, ?_⟩
      have hrep := parseUnary_none_eq_replicate_true φ hp
      conv_lhs => rw [hrep]
      simp [splitUnaryOnes, splitUnaryState_replicate_true, fstWord_pairWord, sndWord_pairWord]
    · refine ⟨k, ?_⟩
      rw [parseUnary_sound hp]
      exact splitUnaryOnes_unary_append k body
  obtain ⟨k, hk⟩ := hones_rep
  rw [hk]
  have heq : List.replicate k true ++ [false] ++ encodeTagPrefix x ++ splitUnaryBody φ =
      unary k ++ (encodeTagPrefix x ++ splitUnaryBody φ) := by
    simp [unary, List.append_assoc]
  rw [heq, splitUnaryBody_unary_append]
  exact unpadLoopState_tag x (splitUnaryBody φ)

private theorem core_or {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) : CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

private theorem core_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_iteBool (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq fun x => by
    cases f x <;> rfl

private theorem core_splitUnaryState : CorePolyTimeFn splitUnaryState := by
  have hstep : CorePolyTimeFn (fun p : Word => splitUnaryStep (fstWord (sndWord p))) := by
    let accFn : Word → Word := fun p => fstWord (sndWord p)
    have hacc : CorePolyTimeFn accFn := core_fst_of core_snd
    have hdone : CorePolyTimeFn (fun p => [(fstWord (accFn p)).headD false]) :=
      core_headD_false (core_fst_of hacc)
    have hones : CorePolyTimeFn (fun p => fstWord (sndWord (accFn p))) :=
      core_fst_of (core_snd_of hacc)
    have hrem : CorePolyTimeFn (fun p => sndWord (sndWord (accFn p))) :=
      core_snd_of (core_snd_of hacc)
    have hcond1 : CorePolyTimeFn (fun p => [(fstWord (accFn p)).headD false ||
        (sndWord (sndWord (accFn p))).isEmpty]) :=
      core_or hdone (core_isNil_of hrem)
    have hcond2 : CorePolyTimeFn (fun p => [(sndWord (sndWord (accFn p))).headD false]) :=
      core_headD_false hrem
    have hbrT : CorePolyTimeFn (fun p => pairWord [false]
        (pairWord (true :: fstWord (sndWord (accFn p))) (sndWord (sndWord (accFn p))).tail)) :=
      core_pair (core_const [false]) (core_pair (core_consBit_of hones true) (core_tailW_of hrem))
    have hbrF : CorePolyTimeFn (fun p => pairWord [true]
        (pairWord (fstWord (sndWord (accFn p))) (sndWord (sndWord (accFn p))).tail)) :=
      core_pair (core_const [true]) (core_pair hones (core_tailW_of hrem))
    exact core_iteBool hcond1 hacc (core_iteBool hcond2 hbrT hbrF)
  let P : Word → Word → Prop := fun u acc =>
    isPairWord acc = true ∧ isPairWord (sndWord acc) = true ∧ (fstWord acc).length ≤ 1 ∧
      (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length ≤ u.length
  refine core_loopBits_bounded core_id
    (core_pair (core_const [false]) (core_pair (core_const []) core_id))
    hstep P 4 1 (fun u => ?_) (fun u _ acc hacc => ?_)
  · simp [P, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  · rcases hacc with ⟨hp1, hp2, hd, hlen⟩
    have hacc_len : acc.length ≤ 4 * (u.length + 1) ^ 1 := by
      have hl1 : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
        conv_lhs => rw [← pairWord_of_isPairWord hp1]
        exact pairWord_length _ _
      have hl2 : (sndWord acc).length =
          2 * (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length + 1 := by
        conv_lhs => rw [← pairWord_of_isPairWord hp2]
        exact pairWord_length _ _
      simp only [Nat.pow_one]; omega
    refine ⟨hacc_len, ?_⟩
    unfold splitUnaryStep
    dsimp only
    split_ifs with h1 h2
    · exact ⟨hp1, hp2, hd, hlen⟩
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at h1
      have hne : sndWord (sndWord acc) ≠ [] := h1.2
      have htl : (sndWord (sndWord acc)).tail.length + 1 = (sndWord (sndWord acc)).length := by
        cases h : sndWord (sndWord acc) with
        | nil => exact absurd h hne
        | cons _ _ => simp
      refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
        by simp [fstWord_pairWord], ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons]
      omega
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at h1
      have htl : (sndWord (sndWord acc)).tail.length ≤ (sndWord (sndWord acc)).length := by
        cases sndWord (sndWord acc) <;> simp
      refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
        by simp [fstWord_pairWord], ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord]
      omega

private theorem core_splitUnaryOnes : CorePolyTimeFn splitUnaryOnes :=
  core_fst_of (core_snd_of core_splitUnaryState)

private theorem core_splitUnaryBody : CorePolyTimeFn splitUnaryBody :=
  core_snd_of (core_snd_of core_splitUnaryState)

private def encodeTagStep (acc : Word) : Word :=
  let out := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc
  else if rem.headD false then pairWord (out ++ tagTrue) rem.tail
  else pairWord (out ++ tagFalse) rem.tail

private def encodeTagBitsState (x : Word) : Word :=
  x.foldl (fun acc _ => encodeTagStep acc) (pairWord [] x)

private theorem encodeTagBits_fold :
    ∀ (d x out : Word), d.length = x.length →
      d.foldl (fun acc _ => encodeTagStep acc) (pairWord out x) =
      pairWord (out ++ encodeTagBits x) []
  | [], [], out, _ => by simp [encodeTagBits]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: dt, b :: xt, out, h => by
      have hlen : dt.length = xt.length := by simpa using h
      rw [List.foldl_cons]
      cases b with
      | false =>
          have hst : encodeTagStep (pairWord out (false :: xt)) =
              pairWord (out ++ tagFalse) xt := by
            simp [encodeTagStep, fstWord_pairWord, sndWord_pairWord]
          rw [hst, encodeTagBits_fold dt xt (out ++ tagFalse) hlen]
          simp [encodeTagBits, List.append_assoc]
      | true =>
          have hst : encodeTagStep (pairWord out (true :: xt)) =
              pairWord (out ++ tagTrue) xt := by
            simp [encodeTagStep, fstWord_pairWord, sndWord_pairWord]
          rw [hst, encodeTagBits_fold dt xt (out ++ tagTrue) hlen]
          simp [encodeTagBits, List.append_assoc]

private theorem core_encodeTagPrefix : CorePolyTimeFn encodeTagPrefix := by
  have hstep : CorePolyTimeFn (fun p : Word => encodeTagStep (fstWord (sndWord p))) := by
    let accFn : Word → Word := fun p => fstWord (sndWord p)
    have hacc : CorePolyTimeFn accFn := core_fst_of core_snd
    have hout : CorePolyTimeFn (fun p => fstWord (accFn p)) := core_fst_of hacc
    have hrem : CorePolyTimeFn (fun p => sndWord (accFn p)) := core_snd_of hacc
    exact core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool (core_headD_false hrem)
        (core_pair (core_append hout (core_const tagTrue)) (core_tailW_of hrem))
        (core_pair (core_append hout (core_const tagFalse)) (core_tailW_of hrem)))
  let P : Word → Word → Prop := fun u acc =>
    isPairWord acc = true ∧ (fstWord acc).length + 6 * (sndWord acc).length ≤ 6 * u.length
  have hloop : CorePolyTimeFn encodeTagBitsState := by
    refine core_loopBits_bounded core_id (core_pair (core_const []) core_id)
      hstep P 12 1 (fun u => ?_) (fun u _ acc hacc => ?_)
    · simp [P, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]
    · rcases hacc with ⟨hp, hlen⟩
      have hacc_len : acc.length ≤ 12 * (u.length + 1) ^ 1 := by
        have hl : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
          conv_lhs => rw [← pairWord_of_isPairWord hp]
          exact pairWord_length _ _
        simp only [Nat.pow_one]; omega
      refine ⟨hacc_len, ?_⟩
      unfold encodeTagStep
      dsimp only
      split_ifs with h1 h2
      · exact ⟨hp, hlen⟩
      · simp only [List.isEmpty_iff] at h1
        have htl : (sndWord acc).tail.length + 1 = (sndWord acc).length := by
          cases h : sndWord acc with
          | nil => exact absurd h h1
          | cons _ _ => simp
        refine ⟨isPairWord_pairWord _ _, ?_⟩
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_append, tagTrue,
          List.length_cons, List.length_nil]
        omega
      · simp only [List.isEmpty_iff] at h1
        have htl : (sndWord acc).tail.length + 1 = (sndWord acc).length := by
          cases h : sndWord acc with
          | nil => exact absurd h h1
          | cons _ _ => simp
        refine ⟨isPairWord_pairWord _ _, ?_⟩
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_append, tagFalse,
          List.length_cons, List.length_nil]
        omega
  exact (core_append (core_fst_of hloop) (core_const tagEnd)).of_eq fun x => by
    unfold encodeTagBitsState encodeTagPrefix
    rw [encodeTagBits_fold x x [] rfl, fstWord_pairWord, List.nil_append]

private theorem core_padFormulaWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => padFormulaWord (f x) x) :=
  core_append
    (core_append
      (core_append (core_comp core_splitUnaryOnes hf) (core_const [false]))
      core_encodeTagPrefix)
    (core_comp core_splitUnaryBody hf)

private theorem take4W_eq_tagTrue_length_ge {w : Word} (h : (take4W w == tagTrue) = true) :
    4 ≤ w.length := by
  have heq : take4W w = tagTrue := beq_iff_eq.mp h
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [take4W, headBitW, tagTrue] at heq ⊢

private theorem take6W_eq_tagFalse_length_ge {w : Word} (h : (take6W w == tagFalse) = true) :
    6 ≤ w.length := by
  have heq : take6W w = tagFalse := beq_iff_eq.mp h
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp [take6W, take4W, headBitW, tagFalse] at heq ⊢

private theorem length_tail4 {w : Word} (h : 4 ≤ w.length) :
    w.tail.tail.tail.tail.length + 4 = w.length := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, t⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp

private theorem length_tail6 {w : Word} (h : 6 ≤ w.length) :
    w.tail.tail.tail.tail.tail.tail.length + 6 = w.length := by
  rcases w with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, t⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp

private theorem core_take4W {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => take4W (f x)) :=
  let t1 := core_tailW_of hf
  let t2 := core_tailW_of t1
  let t3 := core_tailW_of t2
  core_append
    (core_append
      (core_append (core_comp core_headBit hf) (core_comp core_headBit t1))
      (core_comp core_headBit t2))
    (core_comp core_headBit t3)

private theorem core_take6W {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => take6W (f x)) :=
  let t4 := core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hf)))
  let t5 := core_tailW_of t4
  core_append
    (core_append (core_take4W hf) (core_comp core_headBit t4))
    (core_comp core_headBit t5)

private theorem core_unpadLoopState : CorePolyTimeFn unpadLoopState := by
  have hstep : CorePolyTimeFn (fun p : Word => unpadStep (fstWord (sndWord p))) := by
    let accFn : Word → Word := fun p => fstWord (sndWord p)
    have hacc : CorePolyTimeFn accFn := core_fst_of core_snd
    have hdone : CorePolyTimeFn (fun p => [(fstWord (accFn p)).headD false]) :=
      core_headD_false (core_fst_of hacc)
    have hout : CorePolyTimeFn (fun p => fstWord (sndWord (accFn p))) :=
      core_fst_of (core_snd_of hacc)
    have hrem : CorePolyTimeFn (fun p => sndWord (sndWord (accFn p))) :=
      core_snd_of (core_snd_of hacc)
    have hcond1 := core_or hdone (core_isNil_of hrem)
    have hcond2 : CorePolyTimeFn (fun p => [take4W (sndWord (sndWord (accFn p))) == tagTrue]) :=
      core_eq (core_take4W hrem) (core_const tagTrue)
    have hcond3 : CorePolyTimeFn (fun p => [take6W (sndWord (sndWord (accFn p))) == tagFalse]) :=
      core_eq (core_take6W hrem) (core_const tagFalse)
    have ht4 := core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hrem)))
    have ht6 := core_tailW_of (core_tailW_of ht4)
    have hbrT := core_pair (core_const [false])
      (core_pair (core_append hout (core_const [true])) ht4)
    have hbrF := core_pair (core_const [false])
      (core_pair (core_append hout (core_const [false])) ht6)
    have hbrE := core_pair (core_const [true]) (core_pair hout hrem)
    exact core_iteBool hcond1 hacc (core_iteBool hcond2 hbrT (core_iteBool hcond3 hbrF hbrE))
  let P : Word → Word → Prop := fun u acc =>
    isPairWord acc = true ∧ isPairWord (sndWord acc) = true ∧ (fstWord acc).length ≤ 1 ∧
      (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length ≤ u.length
  refine core_loopBits_bounded core_id
    (core_pair (core_const [false]) (core_pair (core_const []) core_id))
    hstep P 4 1 (fun u => ?_) (fun u _ acc hacc => ?_)
  · simp [P, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  · rcases hacc with ⟨hp1, hp2, hd, hlen⟩
    have hacc_len : acc.length ≤ 4 * (u.length + 1) ^ 1 := by
      have hl1 : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
        conv_lhs => rw [← pairWord_of_isPairWord hp1]
        exact pairWord_length _ _
      have hl2 : (sndWord acc).length =
          2 * (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length + 1 := by
        conv_lhs => rw [← pairWord_of_isPairWord hp2]
        exact pairWord_length _ _
      simp only [Nat.pow_one]; omega
    refine ⟨hacc_len, ?_⟩
    unfold unpadStep
    dsimp only
    split_ifs with h1 h2 h3
    · exact ⟨hp1, hp2, hd, hlen⟩
    · have hge := take4W_eq_tagTrue_length_ge h2
      have ht4 := length_tail4 hge
      refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
        by simp [fstWord_pairWord], ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_append, List.length_singleton]
      omega
    · have hge := take6W_eq_tagFalse_length_ge h3
      have ht6 := length_tail6 hge
      refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
        by simp [fstWord_pairWord], ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_append, List.length_singleton]
      omega
    · refine ⟨isPairWord_pairWord _ _, by rw [sndWord_pairWord]; exact isPairWord_pairWord _ _,
        by simp [fstWord_pairWord], ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord]
      exact hlen

/-- The tag-extraction function `unpadX` is polynomial-time. -/
theorem core_unpadX : CorePolyTimeFn unpadX :=
  core_fst_of (core_snd_of (core_comp core_unpadLoopState core_splitUnaryBody))

/-! ## Section 7: GSSZ Universal Representation Theorem -/

/-- Non-triviality of a disjoint `NP` pair: both component languages are non-empty. -/
def NonTrivial (P : DisjNPPair) : Prop :=
  (∃ a₀ : Word, P.L₀ a₀ = true) ∧ (∃ b₀ : Word, P.L₁ b₀ = true)

/-- Exact specification of `truthTableVerifier.accepts` via `ttAccepts`. -/
theorem truthTableVerifier_accepts_eq_ttAccepts (x pf : Word) :
    truthTableVerifier.accepts x pf = ttAccepts (pairProof x pf) := by
  have hprog : truthTableVerifier.prog = runBoolBlock truthTableBlock := rfl
  have hc : truthTableVerifier.c = truthTableCost := rfl
  have hk : truthTableVerifier.k = 4 := rfl
  have heval : ∀ z : Word,
      BinaryMachine.evaluate (runBoolBlock truthTableBlock) z
        (truthTableCost * (z.length + 1) ^ 4) = some (ttAccepts z) := by
    intro z
    have h1 : 2 ≤ truthTableCost * (z.length + 1) ^ 4 := by
      have hp := Nat.one_le_pow 4 (z.length + 1) (by omega)
      dsimp only [truthTableCost]; omega
    have hrun := runBoolBlock_eval truthTableBlock_len_pos (x := z)
      (fuel := truthTableCost * (z.length + 1) ^ 4 - 2) (ans := ttAccepts z)
      (fun hi => by
        obtain ⟨tf, RF, htf, hex⟩ := truthTableBlock_exec hi z
        exact ⟨tf, ([], none, RF), by omega, hex⟩)
    exact evaluate_mono_fuel (by omega) hrun
  unfold ClockedVerifierFor.accepts
  rw [hprog, hc, hk, heval]
  cases ttAccepts (pairProof x pf) <;> rfl

/-- Monotonicity of `truthTableVerifier` in proof length: any longer proof still passes. -/
theorem truthTableVerifier_accepts_mono {x pf₁ pf₂ : Word}
    (hacc : truthTableVerifier.accepts x pf₁ = true) (hlen : pf₁.length ≤ pf₂.length) :
    truthTableVerifier.accepts x pf₂ = true := by
  rw [truthTableVerifier_accepts_eq_ttAccepts] at hacc ⊢
  simp only [ttAccepts, unpackPairProof_pairProof] at hacc ⊢
  rcases hdec : decodeFormula x with _ | ⟨n, g⟩
  · simp
  · simp only [hdec, Bool.and_eq_true, decide_eq_true_eq] at hacc ⊢
    exact ⟨hacc.1, by omega⟩

private def accWordFor {L : Word → Bool} (V : ClockedVerifierFor L) (w : Word) : Bool :=
  (BinaryMachine.evaluate V.prog w (V.c * (w.length + 1) ^ V.k) == some true)

private theorem core_accWordFor {L : Word → Bool} (V : ClockedVerifierFor L) :
    CorePolyTimeFn (fun w => [accWordFor V w]) := by
  refine (inBM_P_iff_corePolyTimeFn_singleton _).mp
    ((inBM_P_iff_satInP _).mpr ⟨V.prog, V.c, V.k, fun w => ?_⟩)
  obtain ⟨b, hb⟩ := V.total w
  simp only [accWordFor, hb]
  cases b <;> rfl

private theorem core_not {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

private def gsszPred {L₁ : Word → Bool} (V₀ : CookReckhowVerifier) (f' : Word → Word)
    (V_B : ClockedVerifierFor L₁) (z : Word) : Bool :=
  isPairWord z && !(sndWord z).isEmpty &&
    if (sndWord z).headD false then
      (fstWord z == f' (unpadX (fstWord z))) &&
        accWordFor V_B (pairWord (unpadX (fstWord z)) (sndWord z).tail)
    else
      accWord V₀ (pairWord (fstWord z) (sndWord z).tail)

private theorem core_gsszPred {L₁ : Word → Bool} (V₀ : CookReckhowVerifier) {f' : Word → Word}
    (hf' : CorePolyTimeFn f') (V_B : ClockedVerifierFor L₁) :
    CorePolyTimeFn (fun z => [gsszPred V₀ f' V_B z]) := by
  have hpre : CorePolyTimeFn (fun z => [isPairWord z && !(sndWord z).isEmpty]) :=
    core_and core_isPairWord (core_not (core_isNil_of core_snd))
  have hcond : CorePolyTimeFn (fun z => [(sndWord z).headD false]) := core_headD_false core_snd
  have hunp : CorePolyTimeFn (fun z => unpadX (fstWord z)) := core_comp core_unpadX core_fst
  have hbr1 : CorePolyTimeFn (fun z =>
      [(fstWord z == f' (unpadX (fstWord z))) &&
        accWordFor V_B (pairWord (unpadX (fstWord z)) (sndWord z).tail)]) :=
    core_and (core_eq core_fst (core_comp hf' hunp))
      (core_comp (core_accWordFor V_B) (core_pair hunp (core_tailW_of core_snd)))
  have hbr0 : CorePolyTimeFn (fun z =>
      [accWord V₀ (pairWord (fstWord z) (sndWord z).tail)]) :=
    core_comp (core_accWord V₀) (core_pair core_fst (core_tailW_of core_snd))
  have hite : CorePolyTimeFn (fun z =>
      [if (sndWord z).headD false then
         (fstWord z == f' (unpadX (fstWord z))) &&
           accWordFor V_B (pairWord (unpadX (fstWord z)) (sndWord z).tail)
       else
         accWord V₀ (pairWord (fstWord z) (sndWord z).tail)]) :=
    (core_iteBool hcond hbr1 hbr0).of_eq fun z => by cases (sndWord z).headD false <;> rfl
  exact core_and hpre hite

private theorem gsszPred_pairProof {L₁ : Word → Bool} (V₀ : CookReckhowVerifier) (f' : Word → Word)
    (V_B : ClockedVerifierFor L₁) (φ π : Word) :
    gsszPred V₀ f' V_B (pairProof φ π) =
      match π with
      | [] => false
      | false :: π₀ => V₀.accepts φ π₀
      | true :: w => (φ == f' (unpadX φ)) && V_B.accepts (unpadX φ) w := by
  rw [← pairWord_eq_pairProof]
  cases π with
  | nil => simp [gsszPred, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  | cons b tl =>
      cases b with
      | false =>
          simp only [gsszPred, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.not_false, Bool.and_true, List.headD_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          rw [pairWord_eq_pairProof]
          exact accWord_pairProof V₀ φ tl
      | true =>
          simp only [gsszPred, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.not_false, Bool.and_true, List.headD_cons,
            ↓reduceIte, List.tail_cons]
          rw [pairWord_eq_pairProof]; rfl

private theorem gsszVerifier_exists (P : DisjNPPair) (V₀ : CookReckhowVerifier)
    {f' : Word → Word} (hf' : CorePolyTimeFn f')
    (hsat' : ∀ x : Word, satWord (f' x) = P.L₀ x) (V_B : ClockedVerifierFor P.L₁) :
    ∃ V : CookReckhowVerifier,
      ∀ φ π : Word, V.accepts φ π = gsszPred V₀ f' V_B (pairProof φ π) := by
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP (gsszPred V₀ f' V_B)).mp
    ((inBM_P_iff_corePolyTimeFn_singleton (gsszPred V₀ f' V_B)).mpr (core_gsszPred V₀ hf' V_B))
  refine ⟨{ prog := prog
            c := c
            k := k
            total := fun z => ⟨gsszPred V₀ f' V_B z, hprog z⟩
            sound := fun φ π hacc => by
              rw [hprog] at hacc
              have hRt : gsszPred V₀ f' V_B (pairProof φ π) = true := Option.some.inj hacc
              rw [gsszPred_pairProof] at hRt
              cases π with
              | nil => cases hRt
              | cons b tl =>
                  cases b with
                  | false =>
                      exact V₀.sound φ tl ((V₀.accepts_eq_true_iff _ _).mp hRt)
                  | true =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hRt
                      obtain ⟨hφeq, hBacc⟩ := hRt
                      have hL1 : P.L₁ (unpadX φ) = true :=
                        V_B.sound (unpadX φ) tl ((V_B.accepts_eq_true_iff _ _).mp hBacc)
                      have hL0 : P.L₀ (unpadX φ) = false := P.disjoint' (unpadX φ) hL1
                      have hsat0 : satWord φ = false := by rw [hφeq, hsat', hL0]
                      simp [coSatWord, hsat0]
            complete := fun φ hφ => by
              obtain ⟨π₀, hπ₀⟩ := V₀.complete φ hφ
              refine ⟨false :: π₀, ?_⟩
              rw [hprog, gsszPred_pairProof]
              exact congrArg some ((V₀.accepts_eq_true_iff φ π₀).mpr hπ₀) },
    fun φ π => by
      show (BinaryMachine.evaluate prog (pairProof φ π)
        (c * ((pairProof φ π).length + 1) ^ k) == some true) = gsszPred V₀ f' V_B (pairProof φ π)
      rw [hprog]
      cases gsszPred V₀ f' V_B (pairProof φ π) <;> rfl⟩

/-- Parameterized GSSZ construction over any length-monotone base `CookReckhowVerifier` `V₀`. -/
theorem gssz_canonicalPair_exists_of_base (V₀ : CookReckhowVerifier)
    (hMono : ∀ {x pf₁ pf₂ : Word}, V₀.accepts x pf₁ = true → pf₁.length ≤ pf₂.length →
      V₀.accepts x pf₂ = true) (P : DisjNPPair) :
    ∃ V : CookReckhowVerifier,
      DisjNPReduces P (canonicalPair V) ∧ (NonTrivial P → DisjNPEquiv P (canonicalPair V)) := by
  obtain ⟨f, hf, hsat⟩ := inBM_NP_cookLevin_reduction P.np₀
  obtain ⟨V_B, cB, kB, hVB⟩ :=
    (inNP_iff_exists_polyBounded_verifier P.L₁).mp
      ((UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP P.L₁).mp P.np₁)
  let f' : Word → Word := fun x => padFormulaWord (f x) x
  have hf' : CorePolyTimeFn f' := core_padFormulaWord hf
  have hsat' : ∀ x : Word, satWord (f' x) = P.L₀ x := fun x => by
    dsimp only [f']
    rw [satWord_padFormulaWord, hsat]
  obtain ⟨V, hV_acc⟩ := gsszVerifier_exists P V₀ hf' hsat' V_B
  have hfwd : DisjNPReduces P (canonicalPair V) := by
    refine ⟨fun x => pairWord (f' x) (true :: List.replicate (cB * (x.length + 1) ^ kB) true),
      core_pair hf' (core_consBit_of (core_polyBudget cB kB) true), fun x hx => ?_, fun x hx => ?_⟩
    · dsimp only [canonicalPair, canonSAT]
      rw [isPairWord_pairWord, fstWord_pairWord, Bool.true_and, hsat', hx]
    · obtain ⟨w, hwlen, hwacc⟩ := hVB x hx
      dsimp only [canonicalPair]
      rw [canonREF_eq_true_iff]
      refine ⟨isPairWord_pairWord _ _, true :: w, ?_, ?_⟩
      · simp only [sndWord_pairWord, List.length_cons, List.length_replicate]
        omega
      · rw [fstWord_pairWord, hV_acc, gsszPred_pairProof]
        have hunp : unpadX (f' x) = x := unpadX_padFormulaWord (f x) x
        simp only [hunp, beq_self_eq_true, Bool.true_and]
        exact hwacc
  refine ⟨V, hfwd, fun ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ => ⟨hfwd, ?_⟩⟩
  let bwd : Word → Word := fun z =>
    if isPairWord z then
      if accWord V₀ z then b₀
      else if fstWord z == f' (unpadX (fstWord z)) then unpadX (fstWord z)
      else a₀
    else []
  have hbwd : CorePolyTimeFn bwd := by
    have hunp : CorePolyTimeFn (fun z => unpadX (fstWord z)) := core_comp core_unpadX core_fst
    exact core_iteBool core_isPairWord
      (core_iteBool (core_accWord V₀) (core_const b₀)
        (core_iteBool (core_eq core_fst (core_comp hf' hunp)) hunp (core_const a₀)))
      (core_const [])
  refine ⟨bwd, hbwd, fun z hz => ?_, fun z hz => ?_⟩
  · dsimp only [canonicalPair] at hz
    simp only [canonSAT, Bool.and_eq_true] at hz
    obtain ⟨hp, hsz⟩ := hz
    have htt_f : accWord V₀ z = false := by
      cases htt : accWord V₀ z with
      | false => rfl
      | true =>
          exfalso
          have hacc : V₀.accepts (fstWord z) (sndWord z) = true := by
            rw [← accWord_pairProof, ← pairWord_eq_pairProof, pairWord_of_isPairWord hp]
            exact htt
          have hco := V₀.sound _ _ ((V₀.accepts_eq_true_iff _ _).mp hacc)
          simp [coSatWord, hsz] at hco
    dsimp only [bwd]
    simp only [hp, htt_f, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (fstWord z == f' (unpadX (fstWord z))) = true
    · simp only [heq, ↓reduceIte]
      have hfeq : fstWord z = f' (unpadX (fstWord z)) := beq_iff_eq.mp heq
      rw [← hsat', ← hfeq]
      exact hsz
    · simp only [heq]
      exact ha₀
  · dsimp only [canonicalPair] at hz
    obtain ⟨hp, π, hπlen, hπacc⟩ := (canonREF_eq_true_iff V z).mp hz
    dsimp only [bwd]
    simp only [hp, ↓reduceIte]
    by_cases htt : accWord V₀ z = true
    · simp only [htt, ↓reduceIte]
      exact hb₀
    · simp only [htt]
      rw [hV_acc, gsszPred_pairProof] at hπacc
      cases π with
      | nil => cases hπacc
      | cons b tl =>
          cases b with
          | false =>
              exfalso
              have hle : tl.length ≤ (sndWord z).length := by
                simp only [List.length_cons] at hπlen; omega
              have hmono := hMono hπacc hle
              have haccz : accWord V₀ z = true := by
                rw [← pairWord_of_isPairWord hp, pairWord_eq_pairProof, accWord_pairProof]
                exact hmono
              exact htt haccz
          | true =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hπacc
              obtain ⟨hφeq, hBacc⟩ := hπacc
              have hbeq : (fstWord z == f' (unpadX (fstWord z))) = true := beq_iff_eq.mpr hφeq
              simp only [hbeq, ↓reduceIte]
              exact V_B.sound (unpadX (fstWord z)) tl ((V_B.accepts_eq_true_iff _ _).mp hBacc)

/-- **GSSZ (*SICOMP* 2004) Universal Representation Theorem:**
For every disjoint `NP` pair `P`, there exists a sound and complete `CookReckhowVerifier` `V` such
that `P ≤_m^pp canonicalPair V`; moreover, if `P` is non-trivial (`L₀` and `L₁` both non-empty),
then `canonicalPair V ≤_m^pp P` as well, so `P ≡_m^pp canonicalPair V`. -/
theorem gssz_canonicalPair_exists (P : DisjNPPair) :
    ∃ V : CookReckhowVerifier,
      DisjNPReduces P (canonicalPair V) ∧ (NonTrivial P → DisjNPEquiv P (canonicalPair V)) :=
  gssz_canonicalPair_exists_of_base truthTableVerifier truthTableVerifier_accepts_mono P

/-- **GSSZ Universal Equivalence:** every non-trivial disjoint `NP` pair is `≤_m^pp`-equivalent to
the canonical pair of a Cook–Reckhow proof system. -/
theorem gssz_every_disjNP_equiv_canonicalPair {P : DisjNPPair} (hNT : NonTrivial P) :
    ∃ V : CookReckhowVerifier, DisjNPEquiv P (canonicalPair V) :=
  let ⟨V, _, heq⟩ := gssz_canonicalPair_exists P
  ⟨V, heq hNT⟩

/-! ## Section 8: Full `DisjNP`-Completeness of Optimal Proof Systems -/

/-- **Razborov + GSSZ Completeness:** the canonical pair of an optimal Cook–Reckhow proof system is
`≤_m^pp`-complete for *all* disjoint `NP` pairs (not merely canonical pairs). -/
theorem optimal_proofSystem_implies_complete_for_all_disjNP {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) (P : DisjNPPair) :
    DisjNPReduces P (canonicalPair U) := by
  obtain ⟨V, hPV, _⟩ := gssz_canonicalPair_exists P
  exact disjNPReduces_trans hPV (optimal_proofSystem_implies_complete_canonicalPair hU V)

/-- If an optimal proof system is weakly automatizable, then *every* disjoint `NP` pair is
`P`-separable. -/
theorem optimal_weaklyAutomatizable_implies_all_disjNP_separable {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) (hW : IsWeaklyAutomatizable U) (P : DisjNPPair) :
    IsSeparableInP P :=
  isSeparableInP_of_reduces (optimal_proofSystem_implies_complete_for_all_disjNP hU P) hW

/-- If an optimal proof system has a `P/poly` canonical separator, then *every* disjoint `NP` pair
is `P/poly`-separable. -/
theorem optimal_ppolySeparator_implies_all_disjNP_ppoly_separable {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) (hS : HasPPolyCanonicalSeparator U) (P : DisjNPPair) :
    IsSeparableInPPoly P :=
  isSeparableInPPoly_of_reduces (optimal_proofSystem_implies_complete_for_all_disjNP hU P) hS

end PNP.CanonicalPairsAndOptimalSystems
