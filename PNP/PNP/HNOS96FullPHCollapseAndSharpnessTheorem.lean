/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HNOS96SelfCheckingCoNPAndSigma2CollapseCore

/-!
# Full Polynomial Hierarchy Collapse (`PH = Σ_2^P = Π_2^P`) and Sharpness (HNOS 1996)

This module assembles the flagship collapse theorems, `P`-selective and total-function (`NPMV_t` /
`NPSV_t`) corollaries, sharpness proofs, and executable kernel-checked `decide` witnesses for
Lane A. Hemaspaandra, Ashish V. Naik, Mitsunori Ogiwara, and Alan L. Selman,
*"P-Selective Sets and Reducing Search to Decision vs. Self-Reducibility"*,
*Journal of Computer and System Sciences* **53**(2):194–209 (1996),
`doi:10.1006/jcss.1996.0061` (preliminary version: A. V. Naik, M. Ogiwara, and A. L. Selman,
*8th IEEE Structure in Complexity Theory Conference (SCT '93)*, pp. 52–64,
`doi:10.1109/sct.1993.336541`).

## Main Components

1. **Flagship Collapse Theorems and Corollaries (Section 1).**
   - `hnos96_npmv_refines_npsv_implies_ph_eq_sigma2`:
     `NPMV ⊆_c NPSV → co-NP ⊆ NP/poly ∧ PH = Σ_2^P = Π_2^P`.
   - `hnos96_all_np_npsv_selective_implies_ph_eq_sigma2`: the exact same collapse from the weaker
     hypothesis that every `NP` language is `NPSV`-selective.
   - `hnos96_all_np_p_selective_implies_ph_eq_sigma2`: the exact same collapse when every `NP`
     language is `P`-selective.
   - `InNPMVt`, `InNPSVt`, `refines_total_is_total`, and
     `hnos96_npmv_refines_npsv_implies_npmvt_refines_npsvt`: refinement preserves totality, so
     `NPMV ⊆_c NPSV` entails `NPMV_t ⊆_c NPSV_t`.
2. **Sharpness Theorems (Section 2).**
   - *3-Cycle Tournament Tightness (`tournament_bound_tight_fin3`):* on the 3-vertex
     rock-paper-scissors tournament (`Fin 3`), no single vertex dominates `Fin 3`, whereas `{0, 1}`
     dominates `Fin 3` with cardinality `2 = Nat.log 2 3 + 1`.
   - *7-Vertex Paley Tournament Tightness (`tournament_bound_tight_fin7`):* on the quadratic-residue
     Paley tournament `QR_7` (`Fin 7`), no pair of vertices dominates `Fin 7`, whereas `{0, 1, 2}`
     dominates `Fin 7` with cardinality `3 = Nat.log 2 7 + 1`.
   - *Essentiality of Self-Checking Domination (`domination_check_essential_for_rejection`):*
     omitting the domination clause from `SelfCheckingRejectionPred` allows the empty candidate
     list `D = []` to falsely accept every word `z` even for the all-true language `fun _ => true`.
   - *Essentiality of Symmetry (`symmetry_essential_for_tournament_bound`):* for the non-symmetric
     choice function `sndChoice x y = y` on `Fin n`, the unique dominating subset is all of `Fin n`
     (size `n`, strictly exceeding `Nat.log 2 n + 1` for all `n ≥ 3`).
3. **Executable Kernel-Checked `decide` Witnesses (Section 3).**
   - Concrete `4`-vertex and `7`-vertex tournament dominating-set witnesses (`witness_tour4_dom`,
     `witness_paley7_dom`).
   - Concrete 2-bit word-slice self-checking domination + rejection witness
     (`witness_hnos_self_checking_2bit`) exercising valid domination/rejection, failed domination
     on an undersized candidate set, and rejection failure on an in-language query.

## Scope Notes

- **Total vs. partial multivalued functions.** The pair-selector function `pairSel L` used to
  derive `InNPSVSelective L` from `NPMV ⊆_c NPSV` is partial (undefined when `x ∉ L ∧ y ∉ L`), so
  `hnos96_npmv_refines_npsv_implies_ph_eq_sigma2` assumes refinement for partial `NPMV` functions
  (matching HNOS 1996 Theorem 3.2 / Corollary 3.3). For total functions (`InNPMVt`, `InNPSVt`),
  this module proves that `Refines` preserves totality (`refines_total_is_total`) and hence
  `NPMV ⊆_c NPSV → NPMV_t ⊆_c NPSV_t`.
-/

set_option autoImplicit false

namespace PNP.HNOS96

/-! ## Section 1: Flagship Collapse Theorems, `P`-Selectivity, and `NPMV_t` Corollaries -/

/-- **HNOS (1996), Flagship Theorem 1 (`NPMV ⊆_c NPSV → co-NP ⊆ NP/poly ∧ PH = Σ_2^P = Π_2^P`).**
If every multivalued `NP` function admits a single-valued `NPSV` refinement, then:
1. every `co-NP` language lies in `NP/poly`,
2. every `Σ_k^P` language lies in `Σ_2^P`,
3. every `Π_k^P` language lies in `Σ_2^P`,
4. `PH = Σ_2^P`, and
5. `Σ_2^P = Π_2^P`. -/
theorem hnos96_npmv_refines_npsv_implies_ph_eq_sigma2
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    (∀ L : Lang, InCoNP L → InNPPoly L) ∧
    (∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L) ∧
    (∀ k : Nat, ∀ L : Lang, InPiP k L → InSigmaP 2 L) ∧
    (∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
    (∀ L : Lang, InSigmaP 2 L ↔ InPiP 2 L) := by
  have hCoNP := hnos96_npmv_refines_npsv_implies_coNP_in_npPoly hRef
  have hPH := hnos96_ph_eq_sigma2_of_npmv_refines_npsv hRef
  exact ⟨hCoNP, hPH.1, hPH.2.1, hPH.2.2.1, hPH.2.2.2⟩

/-- **HNOS (1996), Flagship Theorem 2 (`NP ⊆ NPSV-sel → co-NP ⊆ NP/poly ∧ PH = Σ_2^P = Π_2^P`).**
Even the weaker hypothesis that every `NP` language is `NPSV`-selective already yields
`co-NP ⊆ NP/poly` and collapses the entire Polynomial Hierarchy to `Σ_2^P = Π_2^P`. -/
theorem hnos96_all_np_npsv_selective_implies_ph_eq_sigma2
    (hAll : ∀ L : Lang, InNP L → InNPSVSelective L) :
    (∀ L : Lang, InCoNP L → InNPPoly L) ∧
    (∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L) ∧
    (∀ k : Nat, ∀ L : Lang, InPiP k L → InSigmaP 2 L) ∧
    (∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
    (∀ L : Lang, InSigmaP 2 L ↔ InPiP 2 L) := by
  have hCoNP := hnos96_all_np_npsv_selective_implies_coNP_in_npPoly hAll
  have hPH := hnos96_ph_eq_sigma2_of_all_np_npsv_selective hAll
  exact ⟨hCoNP, hPH.1, hPH.2.1, hPH.2.2.1, hPH.2.2.2⟩

/-- **Corollary (`NP ⊆ P-sel → co-NP ⊆ NP/poly ∧ PH = Σ_2^P = Π_2^P`).**
If every `NP` language is `P`-selective, then every `NP` language is `NPSV`-selective, hence
`co-NP ⊆ NP/poly` and `PH = Σ_2^P = Π_2^P`. -/
theorem hnos96_all_np_p_selective_implies_ph_eq_sigma2
    (hAll : ∀ L : Lang, InNP L → InPSelective L) :
    (∀ L : Lang, InCoNP L → InNPPoly L) ∧
    (∀ k : Nat, ∀ L : Lang, InSigmaP k L → InSigmaP 2 L) ∧
    (∀ k : Nat, ∀ L : Lang, InPiP k L → InSigmaP 2 L) ∧
    (∀ L : Lang, InPH L ↔ InSigmaP 2 L) ∧
    (∀ L : Lang, InSigmaP 2 L ↔ InPiP 2 L) :=
  hnos96_all_np_npsv_selective_implies_ph_eq_sigma2
    (fun L hNP => inPSelective_implies_inNPSVSelective hNP (hAll L hNP))

/-- Totality of a multivalued function: every input has at least one output value. -/
def TotalMVFun (f : MVFun) : Prop :=
  ∀ x : Word, Dom f x

/-- `NPMV_t`: total multivalued functions in `NPMV`. -/
def InNPMVt (f : MVFun) : Prop :=
  InNPMV f ∧ TotalMVFun f

/-- `NPSV_t`: total single-valued functions in `NPSV`. -/
def InNPSVt (g : MVFun) : Prop :=
  InNPSV g ∧ TotalMVFun g

/-- Any refinement of a total multivalued function is itself total. -/
theorem refines_total_is_total {g f : MVFun} (hTot : TotalMVFun f) (hRef : Refines g f) :
    TotalMVFun g :=
  fun x => hRef.1 x (hTot x)

/-- **`NPMV ⊆_c NPSV → NPMV_t ⊆_c NPSV_t`.** Every single-valued refinement of a total `NPMV`
function is automatically a total `NPSV` function. -/
theorem hnos96_npmv_refines_npsv_implies_npmvt_refines_npsvt
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f) :
    ∀ f : MVFun, InNPMVt f → ∃ g : MVFun, InNPSVt g ∧ Refines g f := by
  rintro f ⟨hNPMV, hTot⟩
  obtain ⟨g, hNPSV, hgf⟩ := hRef f hNPMV
  exact ⟨g, ⟨hNPSV, refines_total_is_total hTot hgf⟩, hgf⟩

/-- Every `Π_k^P` language belongs to `PH` (since `Π_k^P ⊆ Σ_{k + 1}^P`). -/
theorem inPiP_subset_inPH (k : Nat) {L : Lang} (hL : InPiP k L) : InPH L :=
  ⟨k + 1, inPiP_subset_inSigmaP_succ k hL⟩

/-- Under `NPMV ⊆_c NPSV`, every language in `PH` lies in `Σ_2^P ∩ Π_2^P`. -/
theorem hnos96_npmv_refines_npsv_ph_in_sigma2_inter_pi2
    (hRef : ∀ f : MVFun, InNPMV f → ∃ g : MVFun, InNPSV g ∧ Refines g f)
    {L : Lang} (hL : InPH L) : InSigmaP 2 L ∧ InPiP 2 L := by
  have hCol := hnos96_npmv_refines_npsv_implies_ph_eq_sigma2 hRef
  have hSig2 : InSigmaP 2 L := (hCol.2.2.2.1 L).mp hL
  exact ⟨hSig2, (hCol.2.2.2.2 L).mp hSig2⟩

/-! ## Section 2: Sharpness Theorems -/

/-- Symmetric rock-paper-scissors tournament selector on `Fin 3`: `0` beats `1`, `1` beats `2`,
and `2` beats `0`. -/
def rpsSel (x y : Fin 3) : Fin 3 :=
  if x = y then x
  else if (x.val + 1) % 3 = y.val then x
  else y

/-- `rpsSel` is a symmetric total choice function on `Fin 3`. -/
theorem rpsSel_sym_total :
    ∀ x y : Fin 3, (rpsSel x y = x ∨ rpsSel x y = y) ∧ rpsSel x y = rpsSel y x := by
  decide

/-- No single vertex dominates `Fin 3` under `rpsSel`. -/
theorem rpsSel_no_single_dominator :
    ∀ d : Fin 3, ∃ x : Fin 3, x ≠ d ∧ rpsSel x d ≠ x := by
  decide

/-- **Sharpness 1 (`Fin 3` 3-Cycle Tightness).** For `rpsSel` on `Fin 3`:
1. every subset `D ⊆ Fin 3` of size at most `1` fails to dominate `Fin 3`, and
2. `{0, 1}` of size `2 = Nat.log 2 3 + 1` dominates `Fin 3`.
Thus the `Nat.log 2 |S| + 1` bound in `tournament_exists_log_dominating_set` is tight at `|S| = 3`. -/
theorem tournament_bound_tight_fin3 :
    (∀ D : Finset (Fin 3), D.card ≤ 1 →
      ¬ ∀ x : Fin 3, x ∈ D ∨ ∃ d ∈ D, rpsSel x d = x) ∧
    (let D : Finset (Fin 3) := {0, 1}
     D.card = Nat.log 2 (Finset.univ : Finset (Fin 3)).card + 1 ∧
     ∀ x : Fin 3, x ∈ D ∨ ∃ d ∈ D, rpsSel x d = x) := by
  constructor
  · intro D hcard hdom
    rcases Finset.card_le_one.mp hcard with hle
    by_cases hE : D = ∅
    · subst hE
      rcases hdom 0 with h | ⟨d, hd, _⟩
      · exact Finset.notMem_empty 0 h
      · exact Finset.notMem_empty d hd
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      obtain ⟨x, hxd, hnb⟩ := rpsSel_no_single_dominator d
      rcases hdom x with hxD | ⟨d', hd'D, hbeat⟩
      · exact hxd (hle x hxD d hd)
      · have heq : d' = d := hle d' hd'D d hd
        exact hnb (heq ▸ hbeat)
  · decide

/-- Symmetric quadratic-residue Paley tournament selector on `Fin 7`: `x` beats `y` iff
`(x - y) mod 7 ∈ {1, 2, 4}` (the nonzero squares modulo `7`). -/
def paley7Sel (x y : Fin 7) : Fin 7 :=
  let diff := (x.val + 7 - y.val) % 7
  if x = y then x
  else if diff = 1 || diff = 2 || diff = 4 then x
  else y

/-- `paley7Sel` is a symmetric total choice function on `Fin 7`. -/
theorem paley7Sel_sym_total :
    ∀ x y : Fin 7, (paley7Sel x y = x ∨ paley7Sel x y = y) ∧ paley7Sel x y = paley7Sel y x := by
  decide

/-- No pair of vertices dominates `Fin 7` under the Paley tournament `paley7Sel` (the classic
2-paradoxical tournament property). -/
theorem paley7Sel_no_pair_dominator :
    ∀ a b : Fin 7, ∃ x : Fin 7, x ≠ a ∧ x ≠ b ∧ paley7Sel x a ≠ x ∧ paley7Sel x b ≠ x := by
  decide

/-- **Sharpness 2 (`Fin 7` Paley Tournament Tightness).** For `paley7Sel` on `Fin 7`:
1. every subset `D ⊆ Fin 7` of size at most `2` fails to dominate `Fin 7`, and
2. `{0, 1, 2}` of size `3 = Nat.log 2 7 + 1` dominates `Fin 7`.
Thus the `Nat.log 2 |S| + 1` bound is also tight at `|S| = 7`. -/
theorem tournament_bound_tight_fin7 :
    (∀ D : Finset (Fin 7), D.card ≤ 2 →
      ¬ ∀ x : Fin 7, x ∈ D ∨ ∃ d ∈ D, paley7Sel x d = x) ∧
    (let D : Finset (Fin 7) := {0, 1, 2}
     D.card = Nat.log 2 (Finset.univ : Finset (Fin 7)).card + 1 ∧
     ∀ x : Fin 7, x ∈ D ∨ ∃ d ∈ D, paley7Sel x d = x) := by
  constructor
  · intro D hcard hdom
    have hex : ∃ a b : Fin 7, ∀ d ∈ D, d = a ∨ d = b := by
      have hlen : D.toList.length ≤ 2 := by simpa [Finset.length_toList] using hcard
      match hL : D.toList with
      | [] =>
        exact ⟨0, 0, fun d hd => by
          have : d ∈ D.toList := Finset.mem_toList.mpr hd
          rw [hL] at this; cases this⟩
      | [a] =>
        exact ⟨a, a, fun d hd => by
          have : d ∈ D.toList := Finset.mem_toList.mpr hd
          rw [hL] at this; simp at this; exact Or.inl this⟩
      | [a, b] =>
        exact ⟨a, b, fun d hd => by
          have : d ∈ D.toList := Finset.mem_toList.mpr hd
          rw [hL] at this; simp at this; exact this⟩
      | _ :: _ :: _ :: _ =>
        rw [hL] at hlen; simp at hlen
    obtain ⟨a, b, hab⟩ := hex
    obtain ⟨x, hxa, hxb, hna, hnb⟩ := paley7Sel_no_pair_dominator a b
    rcases hdom x with hxD | ⟨d, hdD, hbeat⟩
    · rcases hab x hxD with rfl | rfl
      · exact hxa rfl
      · exact hxb rfl
    · rcases hab d hdD with rfl | rfl
      · exact hna hbeat
      · exact hnb hbeat
  · decide

/-- Weakened rejection predicate obtained from `SelfCheckingRejectionPred` by omitting the
self-checking domination clause. -/
def WeakenedRejectionPred (L : Lang) (G : WordProg) (pG : PolyBound) (M : Nat) (z : Word) :
    Prop :=
  ∃ D : List Word, D.length ≤ M + 1 ∧
    (∀ d ∈ D, d.length = M ∧ L d = true) ∧
    (z ∉ D ∧ ∀ i : Fin D.length, ∀ wg : Word, wg.length ≤ pG.eval (3 * M + 1) →
      G.eval (pairWord (pairWord z D[i.val]) wg) ≠ true :: z)

/-- **Sharpness 3A (Empty-List Collapse Without Domination Check).** Omitting the domination
clause from `SelfCheckingRejectionPred` makes the weakened predicate vacuously true for EVERY
language `L`, transducer `G`, bound `pG`, length `M`, and word `z`, simply by choosing `D = []`. -/
theorem weakenedRejectionPred_accepts_all (L : Lang) (G : WordProg) (pG : PolyBound)
    (M : Nat) (z : Word) :
    WeakenedRejectionPred L G pG M z :=
  ⟨[], Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil),
    List.not_mem_nil, fun i => Fin.elim0 i⟩

/-- **Sharpness 3B (Self-Checking Domination Is Essential for Soundness).** On the all-true
language `L_all = fun _ => true` (whose complement is empty), `WeakenedRejectionPred` accepts
every word `z`, whereas `SelfCheckingRejectionPred` rejects every word `z` of length `M` for
any symmetric `NPSV`-selector of `L_all`. -/
theorem domination_check_essential_for_rejection (M : Nat) (z : Word) (hz : z.length = M) :
    let L_all : Lang := fun _ => true
    ∃ (G : WordProg) (tG pG : PolyBound), Clocked G tG ∧
      WeakenedRejectionPred L_all G pG M z ∧
      ¬ SelfCheckingRejectionPred L_all G pG M z := by
  let L_all : Lang := fun _ => true
  have hP : InP L_all := by
    obtain ⟨T, hT⟩ := (WordProg.const [true]).exists_clock
    exact ⟨.const [true], T, hT, fun _ => rfl⟩
  obtain ⟨g, hSel, hSym⟩ := npsv_selector_symmetrize (inP_implies_inNPSVSelective hP)
  have ⟨⟨⟨G, tG, pG, htG, hG_spec⟩, _⟩, _, _⟩ := hSel
  refine ⟨G, tG, pG, htG, weakenedRejectionPred_accepts_all L_all G pG M z, ?_⟩
  rw [selfCheckingRejectionPred_iff hSel hSym ⟨htG, hG_spec⟩ hz]
  simp [L_all]

/-- Non-symmetric choice function that always picks its second argument. -/
def sndChoice {α : Type*} (_x y : α) : α := y

/-- **Sharpness 4 (Symmetry Is Essential for the Logarithmic Tournament Bound).** Under the
non-symmetric total choice function `sndChoice x y = y` on `Fin n`, any dominating set
`D ⊆ Fin n` must equal all of `Fin n`, so `D.card = n` (strictly exceeding `Nat.log 2 n + 1`
for every `n ≥ 3`, e.g., `n = 4`). -/
theorem symmetry_essential_for_tournament_bound :
    (∀ (n : Nat) (D : Finset (Fin n)),
      (∀ x : Fin n, x ∈ D ∨ ∃ d ∈ D, sndChoice x d = x) → D = Finset.univ) ∧
    (∀ D : Finset (Fin 4),
      (∀ x : Fin 4, x ∈ D ∨ ∃ d ∈ D, sndChoice x d = x) →
        Nat.log 2 (Finset.univ : Finset (Fin 4)).card + 1 < D.card) := by
  have hfull : ∀ (n : Nat) (D : Finset (Fin n)),
      (∀ x : Fin n, x ∈ D ∨ ∃ d ∈ D, sndChoice x d = x) → D = Finset.univ := by
    intro n D hdom
    ext x
    simp only [Finset.mem_univ, iff_true]
    rcases hdom x with hxD | ⟨d, hdD, hbeat⟩
    · exact hxD
    · simp only [sndChoice] at hbeat
      exact hbeat ▸ hdD
  refine ⟨hfull, fun D hdom => ?_⟩
  rw [hfull 4 D hdom]
  decide

/-! ## Section 3: Executable Kernel-Checked `decide` Witnesses -/

/-- Concrete 4-vertex symmetric tournament selector on `Fin 4`: a 3-cycle on `{0, 1, 2}` together
with a source `3` that beats `0` and loses to `1, 2`. -/
def tour4Sel (x y : Fin 4) : Fin 4 :=
  if x = y then x
  else match x.val, y.val with
    | 0, 1 | 1, 0 => 0
    | 1, 2 | 2, 1 => 1
    | 2, 0 | 0, 2 => 2
    | 3, 0 | 0, 3 => 3
    | 1, 3 | 3, 1 => 1
    | 2, 3 | 3, 2 => 2
    | _, _ => x

/-- **Executable `decide` Witness 1 (`Fin 4` Tournament).** `tour4Sel` is symmetric and total,
and `{0, 1}` is a dominating set of cardinality `2 ≤ Nat.log 2 4 + 1 = 3`. -/
theorem witness_tour4_dom :
    (∀ x y : Fin 4, (tour4Sel x y = x ∨ tour4Sel x y = y) ∧ tour4Sel x y = tour4Sel y x) ∧
    (let D : Finset (Fin 4) := {0, 1}
     D.card ≤ Nat.log 2 (Finset.univ : Finset (Fin 4)).card + 1 ∧
     ∀ x : Fin 4, x ∈ D ∨ ∃ d ∈ D, tour4Sel x d = x) := by
  decide

/-- **Executable `decide` Witness 2 (`Fin 7` Paley Tournament).** `paley7Sel` is symmetric and
total, and `{0, 1, 2}` dominates `Fin 7` with exact optimal cardinality `3 = Nat.log 2 7 + 1`. -/
theorem witness_paley7_dom :
    (∀ x y : Fin 7, (paley7Sel x y = x ∨ paley7Sel x y = y) ∧ paley7Sel x y = paley7Sel y x) ∧
    (let D : Finset (Fin 7) := {0, 1, 2}
     D.card = 3 ∧
     D.card ≤ Nat.log 2 (Finset.univ : Finset (Fin 7)).card + 1 ∧
     ∀ x : Fin 7, x ∈ D ∨ ∃ d ∈ D, paley7Sel x d = x) := by
  decide

/-- Toy 2-bit language for executable HNOS self-checking tests: accepts `{01, 10, 11}` and
rejects `00` (encoding `Fin 4` as `0 = 00`, `1 = 01`, `2 = 10`, `3 = 11`). -/
def toyLang2 (x : Fin 4) : Bool :=
  x.val ≠ 0

/-- Toy symmetric deterministic selector for `toyLang2`: a 3-cycle on the three members
`{1, 2, 3}` (`1` beats `2`, `2` beats `3`, `3` beats `1`), returning the unique member when
paired with the non-member `0`. -/
def toySel2 (x y : Fin 4) : Option (Fin 4) :=
  match x.val, y.val with
  | 0, 0 => none
  | 0, _ => some y
  | _, 0 => some x
  | 1, 1 => some 1
  | 2, 2 => some 2
  | 3, 3 => some 3
  | 1, 2 | 2, 1 => some 1
  | 2, 3 | 3, 2 => some 2
  | 3, 1 | 1, 3 => some 3
  | _, _ => none

/-- Executable HNOS self-checking domination check on `toyLang2`: checks that `D ⊆ toyLang2`,
`|D| ≤ 3`, and every `u ∈ toyLang2` either lies in `D` or defeats some `d ∈ D` under `toySel2`
(`toySel2 u d ≠ some d`). -/
def toySelfCheckingDom (D : List (Fin 4)) : Bool :=
  decide (D.length ≤ 3) &&
  D.all (fun d => toyLang2 d) &&
  (List.finRange 4).all fun u =>
    !toyLang2 u || D.any fun d => decide (u = d) || decide (toySel2 u d ≠ some d)

/-- Executable HNOS rejection check on `toyLang2`: checks that `z ∉ D` and `z` never beats any
`d ∈ D` under `toySel2` (`toySel2 z d ≠ some z`). -/
def toyRejectionCheck (D : List (Fin 4)) (z : Fin 4) : Bool :=
  D.all fun d => decide (z ≠ d) && decide (toySel2 z d ≠ some z)

/-- **Executable `decide` Witness 3 (Concrete HNOS Self-Checking Domination and Rejection).**
On the 2-bit slice `{0, 1, 2, 3}` with `toyLang2 = {1, 2, 3}`:
1. `D = [1, 2]` passes the self-checking domination check AND accepts the non-member `0`,
2. `D = [1, 2]` rejects every in-language query `1, 2, 3` in the rejection check,
3. an undersized candidate `D = [1]` FAILS the self-checking domination check, and
4. the empty candidate `D = []` FAILS the self-checking domination check (even though it passes
   the bare rejection check on `1`, demonstrating why self-checking domination is essential). -/
theorem witness_hnos_self_checking_2bit :
    (toySelfCheckingDom [1, 2] = true ∧ toyRejectionCheck [1, 2] 0 = true) ∧
    (toyRejectionCheck [1, 2] 1 = false ∧
      toyRejectionCheck [1, 2] 2 = false ∧
      toyRejectionCheck [1, 2] 3 = false) ∧
    (toySelfCheckingDom [1] = false) ∧
    (toySelfCheckingDom [] = false ∧ toyRejectionCheck [] 1 = true) := by
  decide

end PNP.HNOS96
