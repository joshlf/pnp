/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.CopyLemmaAndZhangYeungCore
import PNP.GroupEntropySubspaceCore
import PNP.GroupEntropyAndSubspaceRankHierarchyCore

/-!
# Vámos Secret Sharing, Csirmaz's Barrier, Beimel–Orlov Linear Ceiling, & PANDA Join Gap

This module formalizes the information-theoretic theory of secret sharing over Shannon polymatroids
(`Γ_{n+1}`) and almost-entropic cones (`closure(Γ^*_{n+1})`), establishing both the non-Shannon
lower bounds on the Vámos matroid ports and the sharp linear ceilings on Shannon and small-variable
non-Shannon lower-bound techniques:

1. **Access Structures, Secret-Sharing Polymatroids, & Explicit `shareRatio` vs. `infoRate`
   Convention (`Section 1`):**
   - Defines monotone `AccessStructure n` and `IsSecretSharingPolymatroid Γ h` on `Fin (n + 1)`
     with the secret at `secretIdx n := Fin.last n` and participants at `i.castSucc`.
   - Enforces the explicit reciprocal convention: **share ratio**
     `shareRatio hn h := max_i H(S_i) / H(S) ≥ 1` (`σ`) versus **information rate**
     `infoRate hn h := H(S) / max_i H(S_i) = σ⁻¹ ≤ 1` (`ρ`), with exact reciprocal lemmas
     `infoRate_eq_inv_shareRatio` and `infoRate_le_iff_le_shareRatio`.
2. **Brickell–Davenport (`'91`) Ideal Unit-Share Characterization (`Section 2`):**
   - Proves that every ideal (`σ = 1`, `ρ = 1`) secret-sharing polymatroid with every participant
     relevant assigns exact unit shares `H(S_i) = H(S)` to every participant.
3. **Csirmaz (`'97`) `Ω(n / log n)` Lower Bound vs. Shannon Ceiling `σ ≤ n` (`Section 3`):**
   - Constructs Csirmaz's explicit access structure `csirmazAccess d` on `n = d + 2^d` participants
     and proves `((2^d - 1) : ℝ) / d ≤ shareRatio` (`infoRate ≤ d / (2^d - 1)`) for EVERY
     secret-sharing polymatroid (`csirmaz_shareRatio_lower_bound`).
   - Constructs the pair-bit polymatroid family `boVec c Γ := c • pairSumVec n + deltaAccessVec Γ`
     realizing EVERY `AccessStructure n` (`c ≥ 1`) with `shareRatio ≤ c * (n - 1) + 1 ≤ c * n`;
     setting `c = 1` proves Csirmaz's Shannon ceiling `σ ≤ n` (`csirmaz_shannon_upper_bound`).
4. **Vámos Matroid Ports `V_6` & `V_1` Non-Shannon Lower Bounds (`Section 4`):**
   - Connects `vamosV6Access` (middle-element port) and `vamosV1Access` (end-element port) directly
     to `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid`.
   - On `V_6`: proves **`BLP '08` `σ ≥ 10/9` (`ρ ≤ 9/10`)** via `zhangYeung_ineq_almostEntropic`
     and **`Metcalf–Burton '11` `σ ≥ 19/17` (`ρ ≤ 17/19`)** via `matusC_ineq_almostEntropic 2`.
   - On `V_1`: averages over the `16` automorphisms of `V_8` fixing the secret (`avgV1`) and proves
     **`σ ≥ 9/8` (`ρ ≤ 8/9`)** via a verified `22`-inequality Zhang–Yeung certificate, immediately
     yielding both `Metcalf–Burton '11` (`σ ≥ 21/19`, `ρ ≤ 19/21`) and `BLP '08` (`σ ≥ 11/10`,
     `ρ ≤ 10/11`), and deduces **Seymour (`'92`)** non-ideality of both Vámos ports.
5. **Beimel–Orlov (`'11`) `O(n)` Ceiling for All `4`-Variable & `5`-Variable `Kinser_5`
   Inequalities (`Section 5`):**
   - Proves via a choice-free kernel-verified `6`-tuple witness cover
     (`beimel_orlov_clique_witness_decide`) and `ingletonCone4_eq_subspaceRankCone4` that for EVERY
     `AccessStructure n` (`n ≥ 1`), the diagonal-inclusive `O(n)` polymatroid `boVecLE 3 Γ`
     (`shareRatio ≤ 4 * n`, `infoRate ≥ 1 / (4 * n)`) has **every `4`-subset pullback in
     `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`** — simultaneously obeying **every** `4`-variable
     Shannon and non-Shannon inequality (including Zhang–Yeung, all Matúš `M_s^{(A)}`, `M_s^{(C)}`,
     and Ingleton) as well as **every** `5`-subset `Kinser_5` inequality (`beimel_orlov_linear_ceiling`).
6. **`AKNS '17/'25` `PANDA` Zhang–Yeung `N^{1/11}` Join-Size Gap (`Section 6`):**
   - Proves that every `h ∈ AlmostEntropicCone 4` obeying the `4`-variable Vámos degree/FD database
     constraints satisfies `h Finset.univ ≤ 43 / 11`, whereas `vamos4Vec ∈ PolymatroidCone 4`
     achieves `4 = 44 / 11` (`panda_almostEntropic_upper_bound`, `panda_polymatroid_gap`).

## References & Prior Art

- Ernest F. Brickell and Daniel M. Davenport (`Brickell–Davenport '91`), *"On the classification of
  ideal secret sharing schemes"*, *J. Cryptology* 4(2):123–134 (`doi:10.1007/BF00196772`).
- Paul D. Seymour (`Seymour '92`), *"On secret-sharing matroids"*, *J. Combin. Theory Ser. B*
  56(1):69–73 (`doi:10.1016/0095-8956(92)90007-K`).
- László Csirmaz (`Csirmaz '97`), *"The size of a share must be large"*, *J. Cryptology*
  10(4):223–231 (`doi:10.1007/s001459900029`).
- Amos Beimel, Noam Livne, and Carles Padró (`BLP '08`), *"Matroids can be far from ideal secret
  sharing"*, *TCC 2008*, LNCS 4948:194–212 (`doi:10.1007/978-3-540-78524-8_12`);
  Amos Beimel and Noam Livne (`Beimel–Livne '08`), *IEEE Trans. Inf. Theory* 54(6):2626–2643
  (`doi:10.1109/TIT.2008.921708`).
- Jessica Ruth Metcalf-Burton (`Metcalf-Burton '11`), *"Improved upper bounds for the information
  rates of the secret sharing schemes induced by the Vámos matroid"*, *Discrete Math.*
  311(8–9):651–662 (`doi:10.1016/j.disc.2011.01.003`).
- Amos Beimel and Ilan Orlov (`Beimel–Orlov '11`), *"Secret sharing and non-Shannon information
  inequalities"*, *IEEE Trans. Inf. Theory* 57(9):5634–5649 (`doi:10.1109/TIT.2011.2162183`).
- Mahmoud Abo Khamis, Hung Q. Ngo, and Dan Suciu (`AKNS '17/'25`), *"What do Shannon-type
  inequalities, submodular width, and disjunctive Datalog have to do with one another?"*, *PODS 2017*
  (`doi:10.1145/3034786.3056105`) and *TheoretiCS* 4:12 (2025) (`doi:10.46298/theoretics.25.12`).
- Prior Lean 4 information-theory and secret-sharing formalizations credited to
  `https://github.com/cslib-community/cslib-frontier` (`Shearer.lean`, `Fano.lean`,
  `SecretSharing/*`) and `https://github.com/google-deepmind/formal-papers` (`ZhangYeung.lean`,
  `AlmostEntropic.lean`, commit `91adefe6`); non-duplicated contributions here include Csirmaz's
  `Ω(n / log n)` lower bound and `σ ≤ n` Shannon barrier, Vámos `V_6` / `V_1` non-Shannon share
  ratio bounds (`19/17`, `9/8 ≥ 21/19`), Beimel–Orlov's `O(n)` ceiling, and `AKNS` `PANDA` `43/11`.
-/

set_option autoImplicit false

namespace PNP.VamosSecretSharingAndCsirmazBarrierCore

open scoped BigOperators
open PNP.AHKChowRingAndBrandenIngletonCore
open PNP.CopyLemmaAndZhangYeungCore
open PNP.GroupEntropySubspaceCore
open PNP.GroupEntropyAndSubspaceRankHierarchyCore

/-! ## Section 1: Access Structures, Secret-Sharing Polymatroids, & `shareRatio` vs. `infoRate` -/

section AccessStructuresAndRates

/-- A monotone secret-sharing access structure on `n` participants (`Fin n`): `∅` is unauthorized,
`Finset.univ` is authorized, and any superset of an authorized set is authorized. -/
structure AccessStructure (n : Nat) where
  -- Predicate classifying authorized participant subsets.
  auth : Finset (Fin n) → Prop
  -- The empty participant set cannot reconstruct the secret.
  not_empty : ¬ auth ∅
  -- The grand coalition of all participants can reconstruct the secret.
  univ_auth : auth Finset.univ
  -- Authorization is closed upward under subset inclusion.
  mono : ∀ {X Y : Finset (Fin n)}, X ⊆ Y → auth X → auth Y

/-- Index of the secret random variable in `Fin (n + 1)` (`Fin.last n`). -/
def secretIdx (n : Nat) : Fin (n + 1) := Fin.last n

/-- Embed a participant subset `X : Finset (Fin n)` into `Finset (Fin (n + 1))` via `Fin.castSucc`. -/
def liftPart {n : Nat} (X : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  X.map Fin.castSuccEmb

/-- Project a subset `S : Finset (Fin (n + 1))` onto the participant set `Fin n` by dropping the
secret index `secretIdx n`. -/
def projPart {n : Nat} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.castSucc ∈ S

/-- A participant index `i.castSucc` is never equal to `secretIdx n`. -/
theorem castSucc_ne_secretIdx {n : Nat} (i : Fin n) : i.castSucc ≠ secretIdx n :=
  Fin.castSucc_lt_last i |>.ne

/-- `secretIdx n` never lies in `liftPart X`. -/
theorem secretIdx_notMem_liftPart {n : Nat} (X : Finset (Fin n)) :
    secretIdx n ∉ liftPart X := by
  simp only [liftPart, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
  intro i _ h; exact castSucc_ne_secretIdx i h

/-- Membership characterization of `liftPart X`. -/
theorem castSucc_mem_liftPart {n : Nat} (X : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ liftPart X ↔ i ∈ X := by
  simp [liftPart]

/-- Membership characterization of `projPart S`. -/
theorem mem_projPart {n : Nat} (S : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ projPart S ↔ i.castSucc ∈ S := by
  simp [projPart]

/-- `projPart (liftPart X) = X`. -/
theorem projPart_liftPart {n : Nat} (X : Finset (Fin n)) : projPart (liftPart X) = X := by
  ext i; simp [projPart, liftPart]

/-- `projPart (liftPart X ∪ {secretIdx n}) = X`. -/
theorem projPart_liftPart_union_secret {n : Nat} (X : Finset (Fin n)) :
    projPart (liftPart X ∪ {secretIdx n}) = X := by
  ext i; simp [projPart, liftPart, castSucc_ne_secretIdx i]

/-- `projPart` preserves subset inclusion. -/
theorem projPart_mono {n : Nat} {S T : Finset (Fin (n + 1))} (h : S ⊆ T) :
    projPart S ⊆ projPart T := fun i hi =>
  (mem_projPart T i).mpr (h ((mem_projPart S i).mp hi))

/-- `projPart` commutes with union. -/
theorem projPart_union {n : Nat} (S T : Finset (Fin (n + 1))) :
    projPart (S ∪ T) = projPart S ∪ projPart T := by
  ext i; simp [projPart, Finset.mem_union]

/-- `projPart` commutes with intersection. -/
theorem projPart_inter {n : Nat} (S T : Finset (Fin (n + 1))) :
    projPart (S ∩ T) = projPart S ∩ projPart T := by
  ext i; simp [projPart, Finset.mem_inter]

/-- `liftPart` commutes with union. -/
theorem liftPart_union {n : Nat} (X Y : Finset (Fin n)) :
    liftPart (X ∪ Y) = liftPart X ∪ liftPart Y :=
  Finset.map_union _ _

/-- `liftPart` commutes with intersection. -/
theorem liftPart_inter {n : Nat} (X Y : Finset (Fin n)) :
    liftPart (X ∩ Y) = liftPart X ∩ liftPart Y :=
  Finset.map_inter _ _

/-- `liftPart` preserves `∅`. -/
theorem liftPart_empty {n : Nat} : liftPart (∅ : Finset (Fin n)) = ∅ :=
  Finset.map_empty _

/-- `liftPart` preserves singletons. -/
theorem liftPart_singleton {n : Nat} (i : Fin n) : liftPart ({i} : Finset (Fin n)) = {i.castSucc} :=
  Finset.map_singleton _ _

/-- **Secret-Sharing Polymatroid (`IsSecretSharingPolymatroid Γ h`):**
A Shannon polymatroid `h : EntropyVec (n + 1)` with positive secret entropy `0 < h {secretIdx n}`
satisfying perfect reconstruction `H(S | X) = 0` on every authorized coalition `Γ.auth X` and
perfect secrecy `I(S; X) = 0` on every unauthorized coalition `¬ Γ.auth X`. -/
structure IsSecretSharingPolymatroid {n : Nat} (Γ : AccessStructure n)
    (h : EntropyVec (n + 1)) : Prop where
  -- Underlying Shannon polymatroid condition (`h ∈ Γ_{n+1}`).
  isPolymatroid : IsPolymatroid h
  -- Positive secret entropy `H(S) > 0`.
  secret_pos : 0 < h {secretIdx n}
  -- Perfect reconstruction: `H(X ∪ {S}) = H(X)` whenever `X` is authorized.
  reconstruct : ∀ X : Finset (Fin n), Γ.auth X →
    h (liftPart X ∪ {secretIdx n}) = h (liftPart X)
  -- Perfect secrecy: `H(X ∪ {S}) = H(X) + H({S})` whenever `X` is unauthorized.
  secrecy : ∀ X : Finset (Fin n), ¬ Γ.auth X →
    h (liftPart X ∪ {secretIdx n}) = h (liftPart X) + h {secretIdx n}

/-- Maximum individual participant share entropy `max_{i ∈ Fin n} h({i.castSucc})`. -/
noncomputable def maxShare {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1)) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => h {i.castSucc})

/-- Every participant's share entropy is at most `maxShare hn h`. -/
theorem single_le_maxShare {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1)) (i : Fin n) :
    h {i.castSucc} ≤ maxShare hn h :=
  Finset.le_sup' (f := fun j : Fin n => h {j.castSucc}) (Finset.mem_univ i)

/-- If every participant's share entropy is at most `B`, then `maxShare hn h ≤ B`. -/
theorem maxShare_le_iff {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1)) {B : ℝ} :
    maxShare hn h ≤ B ↔ ∀ i : Fin n, h {i.castSucc} ≤ B := by
  unfold maxShare
  constructor
  · intro hle i; exact le_trans (Finset.le_sup' (f := fun j : Fin n => h {j.castSucc})
      (Finset.mem_univ i)) hle
  · intro hall; exact Finset.sup'_le _ _ fun i _ => hall i

/-- **Share Ratio (`shareRatio hn h`, `σ = max_i H(S_i) / H(S) ≥ 1`):**
The ratio of the largest participant share size to the secret size. Lower bounds on secret-sharing
complexity take the form `c ≤ shareRatio hn h` (`c ≥ 1`). -/
noncomputable def shareRatio {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1)) : ℝ :=
  maxShare hn h / h {secretIdx n}

/-- **Information Rate (`infoRate hn h`, `ρ = H(S) / max_i H(S_i) = σ⁻¹ ≤ 1`):**
The reciprocal of `shareRatio`: the ratio of secret entropy to maximum share entropy. Upper bounds
on secret-sharing rate take the form `infoRate hn h ≤ c⁻¹` (`c⁻¹ ≤ 1`). -/
noncomputable def infoRate {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1)) : ℝ :=
  h {secretIdx n} / maxShare hn h

/-- Exact reciprocal identity: `infoRate hn h = (shareRatio hn h)⁻¹`. -/
theorem infoRate_eq_inv_shareRatio {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1)) :
    infoRate hn h = (shareRatio hn h)⁻¹ := by
  unfold infoRate shareRatio; rw [inv_div]

/-- Exact equivalence between share-ratio lower bounds `r ≤ σ` and information-rate upper bounds
`ρ ≤ r⁻¹` (for positive secret entropy, positive max share, and `0 < r`). -/
theorem infoRate_le_iff_le_shareRatio {n : Nat} (hn : 0 < n) (h : EntropyVec (n + 1))
    (hs : 0 < h {secretIdx n}) (hm : 0 < maxShare hn h) {r : ℝ} (hr : 0 < r) :
    infoRate hn h ≤ r⁻¹ ↔ r ≤ shareRatio hn h := by
  rw [infoRate_eq_inv_shareRatio]
  have hsr : 0 < shareRatio hn h := div_pos hm hs
  exact inv_le_inv₀ hsr hr

/-- A participant `i : Fin n` is *relevant* in `Γ` if adding `i` turns some unauthorized coalition
`X` into an authorized coalition `insert i X`. -/
def IsRelevant {n : Nat} (Γ : AccessStructure n) (i : Fin n) : Prop :=
  ∃ X : Finset (Fin n), ¬ Γ.auth X ∧ Γ.auth (insert i X)

/-- Every relevant participant `i` must hold a share at least as large as the secret:
`h {secretIdx n} ≤ h {i.castSucc}`. -/
theorem secret_le_share_of_relevant {n : Nat} {Γ : AccessStructure n} {h : EntropyVec (n + 1)}
    (hss : IsSecretSharingPolymatroid Γ h) {i : Fin n} (hrel : IsRelevant Γ i) :
    h {secretIdx n} ≤ h {i.castSucc} := by
  rcases hrel with ⟨X, hno, hyes⟩
  have h1 := hss.secrecy X hno
  have h2 := hss.reconstruct (insert i X) hyes
  have hsub : liftPart X ∪ {secretIdx n} ⊆ liftPart (insert i X) ∪ {secretIdx n} := by
    refine Finset.union_subset_union_left ?_
    exact Finset.map_subset_map.mpr (Finset.subset_insert i X)
  have hmono := hss.isPolymatroid.mono hsub
  have hins : liftPart (insert i X) = liftPart X ∪ {i.castSucc} := by
    ext x; simp [liftPart]
  have hsubm := hss.isPolymatroid.submod (liftPart X) {i.castSucc}
  have hnn := hss.isPolymatroid.nonneg (liftPart X ∩ {i.castSucc})
  rw [h1, h2, hins] at hmono
  linarith

/-- Whenever `Γ` has at least one relevant participant, every secret-sharing polymatroid satisfies
`1 ≤ shareRatio hn h`, `0 < maxShare hn h`, and `infoRate hn h ≤ 1`. -/
theorem shareRatio_ge_one_of_relevant {n : Nat} (hn : 0 < n) {Γ : AccessStructure n}
    {h : EntropyVec (n + 1)} (hss : IsSecretSharingPolymatroid Γ h)
    {i : Fin n} (hrel : IsRelevant Γ i) :
    1 ≤ shareRatio hn h ∧ 0 < maxShare hn h ∧ infoRate hn h ≤ 1 := by
  have hle : h {secretIdx n} ≤ maxShare hn h :=
    (secret_le_share_of_relevant hss hrel).trans (single_le_maxShare hn h i)
  have hm : 0 < maxShare hn h := lt_of_lt_of_le hss.secret_pos hle
  have hsr : 1 ≤ shareRatio hn h := by
    unfold shareRatio; exact (one_le_div hss.secret_pos).mpr hle
  have hir : infoRate hn h ≤ 1 := by
    unfold infoRate; exact (div_le_one hm).mpr hle
  exact ⟨hsr, hm, hir⟩

/-- Positive scalar rescaling `α • h` (`0 < α`) preserves `IsSecretSharingPolymatroid`,
`shareRatio`, and `infoRate`. -/
theorem scale_secretSharingPolymatroid {n : Nat} (hn : 0 < n) {Γ : AccessStructure n}
    {h : EntropyVec (n + 1)} (hss : IsSecretSharingPolymatroid Γ h) {α : ℝ} (hα : 0 < α) :
    IsSecretSharingPolymatroid Γ (fun S => α * h S) ∧
      shareRatio hn (fun S => α * h S) = shareRatio hn h ∧
      infoRate hn (fun S => α * h S) = infoRate hn h := by
  have hpm : IsPolymatroid (fun S => α * h S) :=
    { empty_eq := by rw [hss.isPolymatroid.empty_eq, mul_zero]
      mono := fun hST => mul_le_mul_of_nonneg_left (hss.isPolymatroid.mono hST) hα.le
      submod := fun S T => by
        have := mul_le_mul_of_nonneg_left (hss.isPolymatroid.submod S T) hα.le
        linarith }
  have hss' : IsSecretSharingPolymatroid Γ (fun S => α * h S) :=
    { isPolymatroid := hpm
      secret_pos := mul_pos hα hss.secret_pos
      reconstruct := fun X hX => by rw [hss.reconstruct X hX]
      secrecy := fun X hX => by rw [hss.secrecy X hX, mul_add] }
  have hmax : maxShare hn (fun S => α * h S) = α * maxShare hn h := by
    apply le_antisymm
    · rw [maxShare_le_iff]
      intro i; exact mul_le_mul_of_nonneg_left (single_le_maxShare hn h i) hα.le
    · have h1 : maxShare hn h ≤ (1 / α) * maxShare hn (fun S => α * h S) := by
        rw [maxShare_le_iff]; intro i
        have hi := single_le_maxShare hn (fun S => α * h S) i
        have h2 := mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℝ) ≤ 1 / α)
        have h3 : (1 / α) * (α * h {i.castSucc}) = h {i.castSucc} := by field_simp [hα.ne']
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 hα.le
      have h5 : α * ((1 / α) * maxShare hn (fun S => α * h S)) = maxShare hn (fun S => α * h S) := by
        field_simp [hα.ne']
      linarith
  have hsr : shareRatio hn (fun S => α * h S) = shareRatio hn h := by
    unfold shareRatio; rw [hmax]; field_simp [hα.ne', hss.secret_pos.ne']
  have hir : infoRate hn (fun S => α * h S) = infoRate hn h := by
    rw [infoRate_eq_inv_shareRatio, infoRate_eq_inv_shareRatio, hsr]
  exact ⟨hss', hsr, hir⟩

/-- Normalization to unit secret entropy `h' S := (1 / h {secretIdx n}) * h S`. -/
theorem normalize_secretSharing {n : Nat} (hn : 0 < n) {Γ : AccessStructure n}
    {h : EntropyVec (n + 1)} (hss : IsSecretSharingPolymatroid Γ h) :
    let h' : EntropyVec (n + 1) := fun S => (1 / h {secretIdx n}) * h S
    IsSecretSharingPolymatroid Γ h' ∧ h' {secretIdx n} = 1 ∧
      shareRatio hn h' = shareRatio hn h ∧ infoRate hn h' = infoRate hn h ∧
      (∀ i : Fin n, h' {i.castSucc} ≤ shareRatio hn h) ∧
      (h ∈ AlmostEntropicCone (n + 1) → h' ∈ AlmostEntropicCone (n + 1)) := by
  have hα : 0 < 1 / h {secretIdx n} := one_div_pos.mpr hss.secret_pos
  have hsc := scale_secretSharingPolymatroid hn hss hα
  refine ⟨hsc.1, by field_simp [hss.secret_pos.ne'], hsc.2.1, hsc.2.2, ?_, ?_⟩
  · intro i
    have hi := single_le_maxShare hn (fun S => (1 / h {secretIdx n}) * h S) i
    rw [← hsc.2.1]; unfold shareRatio; dsimp only
    have h1 : (1 / h {secretIdx n}) * h {secretIdx n} = 1 := by field_simp [hss.secret_pos.ne']
    rw [h1, div_one]; exact hi
  · intro halm; exact smul_mem_almostEntropic halm hα.le

end AccessStructuresAndRates

/-! ## Section 2: Brickell–Davenport (`'91`) Ideal Secret Sharing -/

section BrickellDavenportIdeal

/-- An *ideal* secret-sharing polymatroid achieves unit share ratio `shareRatio hn h = 1`
(equivalently unit information rate `infoRate hn h = 1`). -/
def IsIdealSS {n : Nat} (hn : 0 < n) (Γ : AccessStructure n) (h : EntropyVec (n + 1)) : Prop :=
  IsSecretSharingPolymatroid Γ h ∧ shareRatio hn h = 1

/-- **Brickell–Davenport (`'91`) Ideal Unit-Share & Subadditive-Rank Theorem
(`brickell_davenport_ideal_unit_shares`):**
If `h` is an ideal secret-sharing polymatroid for `Γ` and every participant is relevant, then every
participant holds exact unit share entropy `h {i.castSucc} = h {secretIdx n}`, `infoRate hn h = 1`,
and every coalition `X` has entropy bounded by `(X.card : ℝ) * h {secretIdx n}`
(`Brickell–Davenport '91`, `doi:10.1007/BF00196772`). -/
theorem brickell_davenport_ideal_unit_shares {n : Nat} (hn : 0 < n) {Γ : AccessStructure n}
    {h : EntropyVec (n + 1)} (hideal : IsIdealSS hn Γ h)
    (hrel : ∀ i : Fin n, IsRelevant Γ i) :
    (∀ i : Fin n, h {i.castSucc} = h {secretIdx n}) ∧
    infoRate hn h = 1 ∧
    (∀ X : Finset (Fin n), h (liftPart X) ≤ (X.card : ℝ) * h {secretIdx n}) := by
  rcases hideal with ⟨hss, hsr⟩
  have hmax : maxShare hn h = h {secretIdx n} := by
    unfold shareRatio at hsr
    exact (div_eq_one_iff_eq hss.secret_pos.ne').mp hsr
  have hunit : ∀ i : Fin n, h {i.castSucc} = h {secretIdx n} := fun i =>
    le_antisymm (hmax ▸ single_le_maxShare hn h i) (secret_le_share_of_relevant hss (hrel i))
  have hir : infoRate hn h = 1 := by rw [infoRate_eq_inv_shareRatio, hsr, inv_one]
  have hcard : ∀ X : Finset (Fin n), h (liftPart X) ≤ (X.card : ℝ) * h {secretIdx n} := by
    intro X
    induction X using Finset.induction_on with
    | empty =>
        rw [liftPart_empty, hss.isPolymatroid.empty_eq, Finset.card_empty, Nat.cast_zero, zero_mul]
    | @insert a s ha ih =>
        have hins : liftPart (insert a s) = liftPart s ∪ {a.castSucc} := by
          ext x; simp [liftPart]
        have hsub := hss.isPolymatroid.submod (liftPart s) {a.castSucc}
        have hnn := hss.isPolymatroid.nonneg (liftPart s ∩ {a.castSucc})
        rw [hins, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hunit a]
  exact ⟨hunit, hir, hcard⟩

end BrickellDavenportIdeal

/-! ## Section 3: Csirmaz (`'97`) `Ω(n / log n)` Lower Bound vs. Shannon Ceiling `σ ≤ n` -/

section CsirmazLowerAndUpper

/-- Embed `r : Fin d` into the small core set `U` (`0 .. d - 1`) of Csirmaz's access structure on
`d + 2 ^ d` participants. -/
def csirmazUIdx (d : Nat) (r : Fin d) : Fin (d + 2 ^ d) := ⟨r.1, Nat.lt_add_right _ r.2⟩

/-- Embed `j : Fin (2 ^ d)` into the chain set `B` (`d .. d + 2 ^ d - 1`) of Csirmaz's access
structure on `d + 2 ^ d` participants. -/
def csirmazBIdx (d : Nat) (j : Fin (2 ^ d)) : Fin (d + 2 ^ d) := ⟨d + j.1, by omega⟩

/-- The `d`-element core set `U ⊆ Fin (d + 2 ^ d)` in Csirmaz's (`'97`) construction. -/
def csirmazU (d : Nat) : Finset (Fin (d + 2 ^ d)) := Finset.univ.image (csirmazUIdx d)

/-- The `j`-th subset `U_j ⊆ U` encoded in reverse binary order by bitmask `2 ^ d - 1 - j`:
strictly decreasing indices satisfy `j₁ < j₂ → ¬ (U_{j₁} ⊆ U_{j₂})`. -/
def csirmazMaskSub (d : Nat) (j : Fin (2 ^ d)) : Finset (Fin (d + 2 ^ d)) :=
  ((Finset.univ : Finset (Fin d)).filter fun r =>
    ((2 ^ d - 1 - j.1) / 2 ^ r.1) % 2 = 1).image (csirmazUIdx d)

/-- Csirmaz's (`'97`) access structure on `n = d + 2 ^ d` participants: a coalition `X` is authorized
iff there exists `j < 2 ^ d` with `b_j ∈ X` and `U_j ⊆ X`. -/
def csirmazAccess (d : Nat) : AccessStructure (d + 2 ^ d) where
  auth := fun X => ∃ j : Fin (2 ^ d), csirmazBIdx d j ∈ X ∧ csirmazMaskSub d j ⊆ X
  not_empty := by rintro ⟨j, hj, _⟩; exact Finset.notMem_empty _ hj
  univ_auth := ⟨⟨0, pow_pos (by norm_num) d⟩, Finset.mem_univ _, Finset.subset_univ _⟩
  mono := fun hXY ⟨j, hj, hsub⟩ => ⟨j, hXY hj, hsub.trans hXY⟩

private lemma csirmazUIdx_ne_BIdx (d : Nat) (r : Fin d) (j : Fin (2 ^ d)) :
    csirmazUIdx d r ≠ csirmazBIdx d j := by
  intro h; have := congrArg Fin.val h; dsimp [csirmazUIdx, csirmazBIdx] at this; omega

private lemma csirmazUIdx_inj (d : Nat) : Function.Injective (csirmazUIdx d) := fun a b h =>
  Fin.ext (by simpa [csirmazUIdx] using congrArg Fin.val h)

private lemma csirmazBIdx_inj (d : Nat) : Function.Injective (csirmazBIdx d) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; dsimp [csirmazBIdx] at this; omega)

private lemma nat_le_of_bits_le : ∀ (d m₁ m₂ : Nat), m₁ < 2 ^ d → m₂ < 2 ^ d →
    (∀ r : Nat, r < d → (m₁ / 2 ^ r) % 2 = 1 → (m₂ / 2 ^ r) % 2 = 1) → m₁ ≤ m₂ := by
  intro d
  induction d with
  | zero => intro m₁ m₂ h1 h2 _; omega
  | succ k ih =>
      intro m₁ m₂ h1 h2 hbits
      have hq1 : m₁ / 2 < 2 ^ k := by rw [pow_succ'] at h1; omega
      have hq2 : m₂ / 2 < 2 ^ k := by rw [pow_succ'] at h2; omega
      have hq_le : m₁ / 2 ≤ m₂ / 2 := ih (m₁ / 2) (m₂ / 2) hq1 hq2 fun r hr hbit => by
        have hrew : ∀ m : Nat, (m / 2) / 2 ^ r = m / 2 ^ (r + 1) := fun m => by
          rw [Nat.div_div_eq_div_mul, pow_succ']
        rw [hrew] at hbit ⊢
        exact hbits (r + 1) (by omega) hbit
      have hbit0 : m₁ % 2 = 1 → m₂ % 2 = 1 := fun h0 => by
        have h := hbits 0 (by omega)
        simp only [pow_zero, Nat.div_one] at h
        exact h h0
      have hm1 : m₁ = 2 * (m₁ / 2) + m₁ % 2 := (Nat.div_add_mod m₁ 2).symm
      have hm2 : m₂ = 2 * (m₂ / 2) + m₂ % 2 := (Nat.div_add_mod m₂ 2).symm
      have hr1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := by omega
      rcases hr1 with e0 | e1
      · omega
      · have := hbit0 e1; omega

private lemma csirmazMaskSub_not_subset {d : Nat} {j₁ j₂ : Fin (2 ^ d)} (hlt : j₁.1 < j₂.1) :
    ¬ csirmazMaskSub d j₁ ⊆ csirmazMaskSub d j₂ := by
  intro hsub
  have hm_lt : 2 ^ d - 1 - j₂.1 < 2 ^ d - 1 - j₁.1 := by omega
  have h1 : 2 ^ d - 1 - j₁.1 < 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
  have h2 : 2 ^ d - 1 - j₂.1 < 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
  have hle : 2 ^ d - 1 - j₁.1 ≤ 2 ^ d - 1 - j₂.1 :=
    nat_le_of_bits_le d _ _ h1 h2 fun r hr hbit => by
      have hmem1 : csirmazUIdx d ⟨r, hr⟩ ∈ csirmazMaskSub d j₁ := by
        unfold csirmazMaskSub; rw [Finset.mem_image]
        exact ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, rfl⟩
      have hmem2 := hsub hmem1
      unfold csirmazMaskSub at hmem2; rw [Finset.mem_image] at hmem2
      rcases hmem2 with ⟨r', hr', heq⟩
      have hr_eq : r' = ⟨r, hr⟩ := csirmazUIdx_inj d heq
      subst hr_eq; exact (Finset.mem_filter.mp hr').2
  omega

/-- **Csirmaz (`'97`) `Ω(n / log n)` Secret-Sharing Lower Bound (`csirmaz_shareRatio_lower_bound`):**
For every `d ≥ 1` and every Shannon polymatroid `h` realizing `csirmazAccess d` on `n = d + 2 ^ d`
participants, `shareRatio ≥ (2 ^ d - 1) / d` and `infoRate ≤ d / (2 ^ d - 1)`
(`Csirmaz '97`, `doi:10.1007/s001459900029`). -/
theorem csirmaz_shareRatio_lower_bound {d : Nat} (hd : 1 ≤ d)
    {h : EntropyVec (d + 2 ^ d + 1)}
    (hss : IsSecretSharingPolymatroid (csirmazAccess d) h) :
    ((2 ^ d - 1 : Nat) : ℝ) / (d : ℝ) ≤ shareRatio (by have := Nat.one_le_two_pow (n := d); omega) h ∧
    infoRate (by have := Nat.one_le_two_pow (n := d); omega) h ≤ (d : ℝ) / ((2 ^ d - 1 : Nat) : ℝ) := by
  let n : Nat := d + 2 ^ d
  have hn : 0 < n := by have := Nat.one_le_two_pow (n := d); omega
  let B : Nat → Finset (Fin n) := fun k =>
    ((Finset.univ : Finset (Fin (2 ^ d))).filter fun j => j.1 < k).image (csirmazBIdx d)
  let s : Fin (n + 1) := secretIdx n
  -- One telescoping step for `k < 2 ^ d`:
  -- `(h (liftPart (B (k + 1))) - h (liftPart (B k)))`
  -- `- (h (liftPart (B (k + 1) ∪ U) ∪ {s}) - h (liftPart (B k ∪ U) ∪ {s})) ≥ h {s}`.
  have hstep : ∀ k : Nat, k < 2 ^ d →
      h {s} ≤ (h (liftPart (B (k + 1))) - h (liftPart (B k))) -
        (h (liftPart (B (k + 1) ∪ csirmazU d) ∪ {s}) -
          h (liftPart (B k ∪ csirmazU d) ∪ {s})) := by
    intro k hk
    let jk : Fin (2 ^ d) := ⟨k, hk⟩
    let Uk := csirmazMaskSub d jk
    have hUk_sub : Uk ⊆ csirmazU d := fun x hx => by
      unfold Uk csirmazMaskSub at hx; rw [Finset.mem_image] at hx
      rcases hx with ⟨r, _, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    have hBk_sub : B k ⊆ B (k + 1) := by
      intro x hx; unfold B at hx ⊢; rw [Finset.mem_image] at hx ⊢
      rcases hx with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; omega⟩, rfl⟩
    have hBk_ins : B (k + 1) = insert (csirmazBIdx d jk) (B k) := by
      ext x; unfold B; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hjk : j.1 = k
        · left; congr 1; exact Fin.ext hjk
        · right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨jk, by dsimp [jk]; omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
    have hdisj : Disjoint (B (k + 1)) (csirmazU d) := by
      rw [Finset.disjoint_left]; intro x hxB hxU
      unfold B at hxB; unfold csirmazU at hxU
      rcases Finset.mem_image.mp hxB with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hxU with ⟨r, _, hEq⟩
      exact csirmazUIdx_ne_BIdx d r j hEq
    -- `B k ∪ Uk` is UNAUTHORIZED!
    have hno : ¬ (csirmazAccess d).auth (B k ∪ Uk) := by
      rintro ⟨j, hj, hsub⟩
      have hjB : csirmazBIdx d j ∈ B k := by
        rcases Finset.mem_union.mp hj with hB | hU
        · exact hB
        · exact absurd (hUk_sub hU) (Finset.disjoint_left.mp hdisj
            (hBk_sub (by
              -- Wait: `csirmazBIdx d j ∉ csirmazU d` directly!
              exfalso
              rcases Finset.mem_image.mp (hUk_sub hU) with ⟨r, _, hEq⟩
              exact csirmazUIdx_ne_BIdx d r j hEq)))
      rcases Finset.mem_image.mp hjB with ⟨j', hj', hEq⟩
      have hjj : j' = j := csirmazBIdx_inj d hEq
      subst hjj
      have hjlt : j'.1 < k := (Finset.mem_filter.mp hj').2
      have hsub_Uk : csirmazMaskSub d j' ⊆ Uk := fun x hx => by
        rcases Finset.mem_union.mp (hsub hx) with hB | hU
        · exfalso
          rcases Finset.mem_image.mp hB with ⟨j'', _, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨r, _, hEq'⟩
          exact csirmazUIdx_ne_BIdx d r j'' hEq'
        · exact hU
      exact csirmazMaskSub_not_subset (j₁ := j') (j₂ := jk) hjlt hsub_Uk
    -- `B (k + 1) ∪ Uk` is AUTHORIZED!
    have hyes : (csirmazAccess d).auth (B (k + 1) ∪ Uk) :=
      ⟨jk, Finset.mem_union_left _ (hBk_ins ▸ Finset.mem_insert_self _ _), Finset.subset_union_right⟩
    have hsec := hss.secrecy (B k ∪ Uk) hno
    have hrec := hss.reconstruct (B (k + 1) ∪ Uk) hyes
    -- Submodularity 1: `B (k + 1)` and `B k ∪ Uk`!
    have hsm1 := hss.isPolymatroid.submod (liftPart (B (k + 1))) (liftPart (B k ∪ Uk))
    have hu1 : liftPart (B (k + 1)) ∪ liftPart (B k ∪ Uk) = liftPart (B (k + 1) ∪ Uk) := by
      rw [← liftPart_union]; congr 1; ext x; simp only [Finset.mem_union]
      exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inl (hBk_sub h); exact Or.inr h,
        fun h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
    have hi1 : liftPart (B (k + 1)) ∩ liftPart (B k ∪ Uk) = liftPart (B k) := by
      rw [← liftPart_inter]; congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1, hx2 | hxU⟩
        · exact hx2
        · exact absurd (hUk_sub hxU) (Finset.disjoint_left.mp hdisj hx1)
      · intro hx; exact ⟨hBk_sub hx, Or.inl hx⟩
    rw [hu1, hi1] at hsm1
    -- Submodularity 2: `liftPart (B (k + 1) ∪ Uk) ∪ {s}` and `liftPart (B k ∪ U) ∪ {s}`!
    have hsm2 := hss.isPolymatroid.submod
      (liftPart (B (k + 1) ∪ Uk) ∪ {s}) (liftPart (B k ∪ csirmazU d) ∪ {s})
    have hu2 : (liftPart (B (k + 1) ∪ Uk) ∪ {s}) ∪ (liftPart (B k ∪ csirmazU d) ∪ {s}) =
        liftPart (B (k + 1) ∪ csirmazU d) ∪ {s} := by
      ext x; simp only [Finset.mem_union, liftPart, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ((⟨a, ha, rfl⟩ | hxs) | (⟨a, ha, rfl⟩ | hxs))
        · left; refine ⟨a, ?_, rfl⟩
          rcases ha with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (hUk_sub h2)
        · exact Or.inr hxs
        · left; refine ⟨a, ?_, rfl⟩
          rcases ha with h1 | h2
          · exact Or.inl (hBk_sub h1)
          · exact Or.inr h2
        · exact Or.inr hxs
      · rintro (⟨a, ha, rfl⟩ | hxs)
        · rcases ha with h1 | h2
          · exact Or.inl (Or.inl ⟨a, Or.inl h1, rfl⟩)
          · exact Or.inr (Or.inl ⟨a, Or.inr h2, rfl⟩)
        · exact Or.inl (Or.inr hxs)
    have hi2 : (liftPart (B (k + 1) ∪ Uk) ∪ {s}) ∩ (liftPart (B k ∪ csirmazU d) ∪ {s}) =
        liftPart (B k ∪ Uk) ∪ {s} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union, liftPart, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩ | hxs, ⟨b, hb, hba⟩ | hxs'⟩
        · have hab : b = a := Fin.castSucc_inj.mp hba
          subst hab; left; refine ⟨b, ?_, rfl⟩
          rcases ha with h1 | h2
          · rcases hb with h3 | h4
            · exact Or.inl h3
            · exact absurd h4 (Finset.disjoint_left.mp hdisj h1)
          · exact Or.inr h2
        · exact Or.inr hxs'
        · exact Or.inr hxs
        · exact Or.inr hxs
      · rintro (⟨a, ha, rfl⟩ | hxs)
        · rcases ha with h1 | h2
          · exact ⟨Or.inl ⟨a, Or.inl (hBk_sub h1), rfl⟩,
              Or.inl ⟨a, Or.inl h1, rfl⟩⟩
          · exact ⟨Or.inl ⟨a, Or.inr h2, rfl⟩,
              Or.inl ⟨a, Or.inr (hUk_sub h2), rfl⟩⟩
        · exact ⟨Or.inr hxs, Or.inr hxs⟩
    rw [hu2, hi2] at hsm2
    linarith
  -- Telescope `hstep` from `k = 0` to `2 ^ d`!
  have htel : ∀ m : Nat, m ≤ 2 ^ d →
      (m : ℝ) * h {s} ≤ (h (liftPart (B m)) - h (liftPart (B 0))) -
        (h (liftPart (B m ∪ csirmazU d) ∪ {s}) -
          h (liftPart (B 0 ∪ csirmazU d) ∪ {s})) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
        have hk : k < 2 ^ d := by omega
        have h1 := ih (by omega)
        have h2 := hstep k hk
        push_cast; linarith
  have hfull := htel (2 ^ d) le_rfl
  have hB0 : B 0 = ∅ := by ext x; simp [B]
  have hU_no : ¬ (csirmazAccess d).auth (csirmazU d) := by
    rintro ⟨j, hj, _⟩
    rcases Finset.mem_image.mp hj with ⟨r, _, hEq⟩
    exact csirmazUIdx_ne_BIdx d r j hEq
  have hU_sec := hss.secrecy (csirmazU d) hU_no
  have hmono_top := hss.isPolymatroid.mono
    (show liftPart (B (2 ^ d)) ⊆ liftPart (B (2 ^ d) ∪ csirmazU d) ∪ {s} from
      (Finset.map_subset_map.mpr Finset.subset_union_left).trans Finset.subset_union_left)
  rw [hB0, liftPart_empty, hss.isPolymatroid.empty_eq, Finset.empty_union, hU_sec] at hfull
  have hU_lb : ((2 ^ d - 1 : Nat) : ℝ) * h {s} ≤ h (liftPart (csirmazU d)) := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hcast : ((2 ^ d - 1 : Nat) : ℝ) = ((2 ^ d : Nat) : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hcast]; push_cast at hfull ⊢; linarith
  -- Subadditivity on `csirmazU d` (`|U| = d`): `h (liftPart (csirmazU d)) ≤ d * maxShare hn h`!
  have hsubadd : ∀ S : Finset (Fin n), h (liftPart S) ≤ (S.card : ℝ) * maxShare hn h := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        rw [liftPart_empty, hss.isPolymatroid.empty_eq, Finset.card_empty, Nat.cast_zero, zero_mul]
    | @insert a t ha ih =>
        have hins : liftPart (insert a t) = liftPart t ∪ {a.castSucc} := by
          ext x; simp [liftPart]
        have hsm := hss.isPolymatroid.submod (liftPart t) {a.castSucc}
        have hnn := hss.isPolymatroid.nonneg (liftPart t ∩ {a.castSucc})
        have ha_le := single_le_maxShare hn h a
        rw [hins, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
  have hU_card : (csirmazU d).card = d := by
    unfold csirmazU
    rw [Finset.card_image_of_injective _ (csirmazUIdx_inj d), Finset.card_univ, Fintype.card_fin]
  have hU_ub : h (liftPart (csirmazU d)) ≤ (d : ℝ) * maxShare hn h := by
    simpa [hU_card] using hsubadd (csirmazU d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2d_sub_pos : (0 : ℝ) < ((2 ^ d - 1 : Nat) : ℝ) := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast (show 0 < 2 ^ d - 1 by omega)
  have hratio : ((2 ^ d - 1 : Nat) : ℝ) / (d : ℝ) ≤ shareRatio hn h := by
    unfold shareRatio
    rw [div_le_div_iff₀ hd_pos hss.secret_pos]
    linarith
  have hmax_pos : 0 < maxShare hn h := by
    have : (0 : ℝ) < ((2 ^ d - 1 : Nat) : ℝ) * h {s} := mul_pos h2d_sub_pos hss.secret_pos
    nlinarith
  have hrate : infoRate hn h ≤ (d : ℝ) / ((2 ^ d - 1 : Nat) : ℝ) := by
    have hinv : (d : ℝ) / ((2 ^ d - 1 : Nat) : ℝ) = (((2 ^ d - 1 : Nat) : ℝ) / (d : ℝ))⁻¹ := by
      rw [inv_div]
    rw [hinv]
    exact (infoRate_le_iff_le_shareRatio hn h hss.secret_pos hmax_pos
      (div_pos h2d_sub_pos hd_pos)).mpr hratio
  exact ⟨hratio, hrate⟩

/-- The `1`-bit pair polymatroid on `Fin (n + 1)` supported on participants `{i, j}`:
equals `1` iff `i.castSucc ∈ S ∨ j.castSucc ∈ S`, else `0`. -/
def pairBit {n : Nat} (i j : Fin n) : EntropyVec (n + 1) :=
  fun S => if i.castSucc ∈ S ∨ j.castSucc ∈ S then 1 else 0

/-- Every `pairBit i j` lies in `SubspaceRankCone (n + 1)` (`L_{n+1}`), realized by `1`-dimensional
subspaces over `ZMod 2`. -/
theorem pairBit_mem_subspaceRankCone {n : Nat} (i j : Fin n) :
    SubspaceRankCone (n + 1) (pairBit i j) := by
  let W : Fin (n + 1) → Submodule (ZMod 2) (Fin 1 → ZMod 2) := fun k =>
    if k = i.castSucc ∨ k = j.castSucc then ⊤ else ⊥
  refine SubspaceRankCone.of_subspace ⟨ZMod 2, inferInstance, inferInstance, 1, W, ?_⟩
  funext S; unfold pairBit subspaceRankVec
  by_cases hmem : i.castSucc ∈ S ∨ j.castSucc ∈ S
  · simp only [hmem, ↓reduceIte]
    have htop : (⨆ k ∈ S, W k) = ⊤ := by
      apply top_unique
      rcases hmem with hi | hj
      · exact (by simp [W] : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ≤ W i.castSucc).trans
          (le_biSup W hi)
      · exact (by simp [W] : (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) ≤ W j.castSucc).trans
          (le_biSup W hj)
    rw [htop, finrank_top, Module.finrank_fin_fun]; norm_num
  · simp only [hmem, ↓reduceIte]
    have hbot : (⨆ k ∈ S, W k) = ⊥ := by
      rw [eq_bot_iff]
      refine iSup₂_le fun k hk => ?_
      have hne : ¬ (k = i.castSucc ∨ k = j.castSucc) := by
        rintro (rfl | rfl)
        · exact hmem (Or.inl hk)
        · exact hmem (Or.inr hk)
      simp [W, hne]
    rw [hbot, finrank_bot]; norm_num

/-- Set of strictly ordered participant pairs `(i, j) ∈ Fin n × Fin n` with `i < j`. -/
def pairsLT (n : Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

/-- The universal pair-sum polymatroid `f_W (S) := ∑_{i < j} 1[i ∈ S ∨ j ∈ S]` on `Fin (n + 1)`.
It lies in `SubspaceRankCone (n + 1)` (`L_{n+1}`), vanishes on `{secretIdx n}`, equals `n - 1` on
every participant singleton, and has submodularity gap `≥ 1` on incomparable participant sets. -/
def pairSumVec (n : Nat) : EntropyVec (n + 1) :=
  fun S => ∑ p ∈ pairsLT n, pairBit p.1 p.2 S

/-- `pairSumVec n` lies in `SubspaceRankCone (n + 1)` (`L_{n+1}`). -/
theorem pairSumVec_mem_subspaceRankCone (n : Nat) :
    SubspaceRankCone (n + 1) (pairSumVec n) := by
  have hgen : ∀ (P : Finset (Fin n × Fin n)),
      SubspaceRankCone (n + 1) (fun S => ∑ p ∈ P, pairBit p.1 p.2 S) := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
        have h0 : (fun S : Finset (Fin (n + 1)) => ∑ p ∈ (∅ : Finset (Fin n × Fin n)),
            pairBit p.1 p.2 S) = 0 := by funext S; simp
        rw [h0]; exact SubspaceRankCone.zero
    | @insert a s ha ih =>
        have hadd : (fun S : Finset (Fin (n + 1)) => ∑ p ∈ insert a s, pairBit p.1 p.2 S) =
            fun S => pairBit a.1 a.2 S + ∑ p ∈ s, pairBit p.1 p.2 S := by
          funext S; exact Finset.sum_insert ha
        rw [hadd]; exact SubspaceRankCone.add (pairBit_mem_subspaceRankCone a.1 a.2) ih
  exact hgen (pairsLT n)

/-- `pairSumVec n` is a Shannon polymatroid. -/
theorem pairSumVec_isPolymatroid (n : Nat) : IsPolymatroid (pairSumVec n) :=
  almostEntropic_subset_polymatroid (n + 1)
    (subspaceRankCone_subset_almostEntropic (pairSumVec_mem_subspaceRankCone n))

/-- `pairSumVec n` depends only on `projPart S` (invariant under inserting `secretIdx n`). -/
theorem pairSumVec_insert_secret (n : Nat) (S : Finset (Fin (n + 1))) :
    pairSumVec n (S ∪ {secretIdx n}) = pairSumVec n S := by
  unfold pairSumVec
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold pairBit
  simp [castSucc_ne_secretIdx]

/-- `pairSumVec n {secretIdx n} = 0`. -/
theorem pairSumVec_secret (n : Nat) : pairSumVec n {secretIdx n} = 0 := by
  unfold pairSumVec
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold pairBit; simp [castSucc_ne_secretIdx]

/-- On every participant singleton `{i.castSucc}`, `pairSumVec n {i.castSucc} = (n - 1 : Nat)`. -/
theorem pairSumVec_singleton {n : Nat} (_hn : 0 < n) (i : Fin n) :
    pairSumVec n {i.castSucc} = ((n - 1 : Nat) : ℝ) := by
  unfold pairSumVec pairBit
  simp only [Finset.mem_singleton, Fin.castSucc_inj]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bijection between `(pairsLT n).filter (fun p => p.1 = i ∨ p.2 = i)` and `Finset.univ.erase i`!
  let F := (pairsLT n).filter fun p : Fin n × Fin n => p.1 = i ∨ p.2 = i
  have hcard : F.card = (Finset.univ.erase i).card := by
    refine Finset.card_bij (fun p _ => if p.1 = i then p.2 else p.1) ?_ ?_ ?_
    · intro p hp
      simp only [F, pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_erase]
      rcases hp.2 with rfl | rfl
      · simp [hp.1.ne']
      · have hne : p.1 ≠ p.2 := hp.1.ne
        simp [hne]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [F, pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases hp₁.2 with h1 | h1 <;> rcases hp₂.2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
      · have h2' : p₂.1 ≠ i := h2 ▸ hp₂.1.ne
        simp only [h1, h2', ↓reduceIte] at heq
        have : p₂.1 < i := h2 ▸ hp₂.1
        have : i < p₁.2 := h1 ▸ hp₁.1
        rw [heq] at this; exact absurd (lt_trans ‹p₂.1 < i› this) (lt_irrefl _)
      · have h1' : p₁.1 ≠ i := h1 ▸ hp₁.1.ne
        simp only [h1', h2, ↓reduceIte] at heq
        have : p₁.1 < i := h1 ▸ hp₁.1
        have : i < p₂.2 := h2 ▸ hp₂.1
        rw [← heq] at this; exact absurd (lt_trans ‹p₁.1 < i› this) (lt_irrefl _)
      · have h1' : p₁.1 ≠ i := h1 ▸ hp₁.1.ne
        have h2' : p₂.1 ≠ i := h2 ▸ hp₂.1.ne
        simp only [h1', h2', ↓reduceIte] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    · intro j hj
      rw [Finset.mem_erase] at hj
      rcases lt_or_gt_of_ne hj.1 with hji | hij
      · refine ⟨(j, i), ?_, ?_⟩
        · simp [F, pairsLT, hji]
        · simp [hji.ne]
      · refine ⟨(i, j), ?_, ?_⟩
        · simp [F, pairsLT, hij]
        · simp
  have heq_f : (pairsLT n).filter (fun p => p.1 = i ∨ p.2 = i) = F := rfl
  rw [heq_f, hcard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

open Classical in
/-- Access-structure indicator function `δ_Γ(S) := 1` if `secretIdx n ∈ S ∨ Γ.auth (projPart S)`,
else `0`. -/
noncomputable def deltaAccessVec {n : Nat} (Γ : AccessStructure n) : EntropyVec (n + 1) :=
  fun S => if secretIdx n ∈ S ∨ Γ.auth (projPart S) then 1 else 0

/-- `deltaAccessVec Γ` is monotone and takes values in `{0, 1}`. -/
theorem deltaAccessVec_mono {n : Nat} (Γ : AccessStructure n) {S T : Finset (Fin (n + 1))}
    (hST : S ⊆ T) : deltaAccessVec Γ S ≤ deltaAccessVec Γ T := by
  classical
  unfold deltaAccessVec
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rcases h1 with hs | ha
    · exact Or.inl (hST hs)
    · exact Or.inr (Γ.mono (projPart_mono hST) ha)
  · norm_num
  · exact le_rfl

/-- `deltaAccessVec Γ S ∈ [0, 1]`. -/
theorem deltaAccessVec_bounds {n : Nat} (Γ : AccessStructure n) (S : Finset (Fin (n + 1))) :
    0 ≤ deltaAccessVec Γ S ∧ deltaAccessVec Γ S ≤ 1 := by
  classical
  unfold deltaAccessVec; split_ifs <;> norm_num

/-- **Csirmaz / Beimel–Orlov Linear-Share Polymatroid Family (`boVec c Γ`):**
For any `c ≥ 1` and any monotone `AccessStructure n`,
`boVec c Γ S := c * pairSumVec n S + deltaAccessVec Γ S`
realizes `Γ` with share ratio at most `c * (n - 1) + 1 ≤ c * n`. -/
noncomputable def boVec {n : Nat} (c : ℝ) (Γ : AccessStructure n) : EntropyVec (n + 1) :=
  fun S => c * pairSumVec n S + deltaAccessVec Γ S

/-- For every `c ≥ 1` and every `AccessStructure n`, `boVec c Γ` is a secret-sharing polymatroid
for `Γ`. -/
theorem boVec_isSecretSharingPolymatroid {n : Nat} {c : ℝ} (hc : 1 ≤ c)
    (Γ : AccessStructure n) : IsSecretSharingPolymatroid Γ (boVec c Γ) := by
  classical
  have hpmW := pairSumVec_isPolymatroid n
  have hpm : IsPolymatroid (boVec c Γ) :=
    { empty_eq := by
        unfold boVec deltaAccessVec
        have hpe : projPart (∅ : Finset (Fin (n + 1))) = ∅ := by ext i; simp [projPart]
        rw [hpmW.empty_eq, mul_zero, zero_add, hpe]
        simp [Γ.not_empty]
      mono := fun {S T} hST => by
        unfold boVec
        have h1 := mul_le_mul_of_nonneg_left (hpmW.mono hST) (by linarith : 0 ≤ c)
        have h2 := deltaAccessVec_mono Γ hST
        linarith
      submod := fun S T => by
        unfold boVec
        -- Case split on whether `projPart S` and `projPart T` are comparable!
        by_cases hST : projPart S ⊆ projPart T
        · -- Comparable (`projPart S ⊆ projPart T`): `deltaAccessVec` is itself submodular!
          have hd_sm : deltaAccessVec Γ (S ∪ T) + deltaAccessVec Γ (S ∩ T) ≤
              deltaAccessVec Γ S + deltaAccessVec Γ T := by
            dsimp only [deltaAccessVec]
            rw [projPart_union, projPart_inter, Finset.union_eq_right.mpr hST,
              Finset.inter_eq_left.mpr hST]
            by_cases hsS : secretIdx n ∈ S <;> by_cases hsT : secretIdx n ∈ T
            · simp [hsS, hsT]
            · simp only [Finset.mem_union, Finset.mem_inter, hsS, hsT, true_or, and_false,
                false_or, ↓reduceIte]
              split_ifs with h1 h2
              · norm_num
              · exact absurd (Γ.mono hST h1) h2
              · norm_num
              · norm_num
            · simp [hsS, hsT]; linarith
            · simp only [Finset.mem_union, Finset.mem_inter, hsS, hsT, or_self, and_self,
                false_or]
              linarith
          have hW := mul_le_mul_of_nonneg_left (hpmW.submod S T) (by linarith : 0 ≤ c)
          linarith
        · by_cases hTS : projPart T ⊆ projPart S
          · have hd_sm : deltaAccessVec Γ (S ∪ T) + deltaAccessVec Γ (S ∩ T) ≤
                deltaAccessVec Γ S + deltaAccessVec Γ T := by
              unfold deltaAccessVec
              rw [projPart_union, projPart_inter, Finset.union_eq_left.mpr hTS,
                Finset.inter_eq_right.mpr hTS]
              by_cases hsS : secretIdx n ∈ S <;> by_cases hsT : secretIdx n ∈ T
              · simp [hsS, hsT]
              · simp [hsS, hsT]
              · simp only [Finset.mem_union, Finset.mem_inter, hsS, hsT, or_true, false_and,
                  false_or, true_or, ↓reduceIte]
                split_ifs with h1 h2
                · norm_num
                · exact absurd (Γ.mono hTS h1) h2
                · norm_num
                · norm_num
              · simp only [Finset.mem_union, Finset.mem_inter, hsS, hsT, or_self, and_self,
                  false_or]
                linarith
            have hW := mul_le_mul_of_nonneg_left (hpmW.submod S T) (by linarith : 0 ≤ c)
            linarith
          · -- Incomparable: pick `i ∈ projPart S \ projPart T` and `j ∈ projPart T \ projPart S`!
            rw [Finset.not_subset] at hST hTS
            rcases hST with ⟨i, hiS, hiT⟩
            rcases hTS with ⟨j, hjT, hjS⟩
            have hij_ne : i ≠ j := fun h => hiT (h ▸ hjT)
            let p₀ : Fin n × Fin n := if i < j then (i, j) else (j, i)
            have hp₀_mem : p₀ ∈ pairsLT n := by
              unfold pairsLT p₀; rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases lt_or_gt_of_ne hij_ne with hlt | hgt
              · simp [hlt]
              · simp [not_lt.mpr hgt.le, hgt]
            have hp₀_gap : pairBit p₀.1 p₀.2 (S ∪ T) + pairBit p₀.1 p₀.2 (S ∩ T) + 1 =
                pairBit p₀.1 p₀.2 S + pairBit p₀.1 p₀.2 T := by
              have hiS' : i.castSucc ∈ S := (mem_projPart S i).mp hiS
              have hiT' : i.castSucc ∉ T := fun h => hiT ((mem_projPart T i).mpr h)
              have hjT' : j.castSucc ∈ T := (mem_projPart T j).mp hjT
              have hjS' : j.castSucc ∉ S := fun h => hjS ((mem_projPart S j).mpr h)
              unfold p₀ pairBit
              split_ifs <;> simp_all
            have hW_gap : pairSumVec n (S ∪ T) + pairSumVec n (S ∩ T) + 1 ≤
                pairSumVec n S + pairSumVec n T := by
              unfold pairSumVec
              have hterm : ∀ p ∈ pairsLT n,
                  pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T) ≤
                    pairBit p.1 p.2 S + pairBit p.1 p.2 T := fun p _ =>
                (almostEntropic_subset_polymatroid (n + 1)
                  (subspaceRankCone_subset_almostEntropic
                    (pairBit_mem_subspaceRankCone p.1 p.2))).submod S T
              have h1 := Finset.add_sum_erase (pairsLT n)
                (fun p => pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T)) hp₀_mem
              have h2 := Finset.add_sum_erase (pairsLT n)
                (fun p => pairBit p.1 p.2 S + pairBit p.1 p.2 T) hp₀_mem
              have hrest : ∑ p ∈ (pairsLT n).erase p₀,
                  (pairBit p.1 p.2 (S ∪ T) + pairBit p.1 p.2 (S ∩ T)) ≤
                ∑ p ∈ (pairsLT n).erase p₀, (pairBit p.1 p.2 S + pairBit p.1 p.2 T) :=
                Finset.sum_le_sum fun p hp => hterm p (Finset.mem_of_mem_erase hp)
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              linarith
            have hd_gap : deltaAccessVec Γ (S ∪ T) + deltaAccessVec Γ (S ∩ T) ≤
                deltaAccessVec Γ S + deltaAccessVec Γ T + 1 := by
              have hA := deltaAccessVec_bounds Γ (S ∪ T)
              have hB := deltaAccessVec_bounds Γ (S ∩ T)
              have hC := deltaAccessVec_mono Γ (Finset.inter_subset_left (s₁ := S) (s₂ := T))
              have hD := deltaAccessVec_bounds Γ T
              linarith
            nlinarith }
  have hs1 : boVec c Γ {secretIdx n} = 1 := by
    unfold boVec deltaAccessVec
    rw [pairSumVec_secret, mul_zero, zero_add]
    simp
  exact
    { isPolymatroid := hpm
      secret_pos := by rw [hs1]; norm_num
      reconstruct := fun X hX => by
        unfold boVec deltaAccessVec
        rw [pairSumVec_insert_secret, projPart_liftPart_union_secret, projPart_liftPart]
        simp [hX]
      secrecy := fun X hX => by
        unfold boVec deltaAccessVec
        rw [pairSumVec_insert_secret, pairSumVec_secret, mul_zero, zero_add,
          projPart_liftPart_union_secret, projPart_liftPart]
        simp [hX, secretIdx_notMem_liftPart] }

/-- Explicit linear share-ratio upper bound for `boVec c Γ`: for every `n ≥ 1`, `c ≥ 1`, and every
`Γ : AccessStructure n`, `shareRatio hn (boVec c Γ) ≤ c * (n - 1) + 1 ≤ c * n` and
`1 / (c * n) ≤ infoRate hn (boVec c Γ)`. -/
theorem boVec_shareRatio_le {n : Nat} (hn : 0 < n) {c : ℝ} (hc : 1 ≤ c)
    (Γ : AccessStructure n) :
    shareRatio hn (boVec c Γ) ≤ c * (n : ℝ) ∧
    (1 : ℝ) / (c * (n : ℝ)) ≤ infoRate hn (boVec c Γ) := by
  have hs1 : boVec c Γ {secretIdx n} = 1 := by
    unfold boVec deltaAccessVec
    rw [pairSumVec_secret, mul_zero, zero_add]; simp
  have hmax : maxShare hn (boVec c Γ) ≤ c * (n : ℝ) := by
    rw [maxShare_le_iff]; intro i
    unfold boVec
    rw [pairSumVec_singleton hn i]
    have hd := (deltaAccessVec_bounds Γ {i.castSucc}).2
    have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcast]; nlinarith
  have hsr : shareRatio hn (boVec c Γ) ≤ c * (n : ℝ) := by
    unfold shareRatio; rw [hs1, div_one]; exact hmax
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos (by linarith) (by exact_mod_cast hn)
  have hrate : (1 : ℝ) / (c * (n : ℝ)) ≤ infoRate hn (boVec c Γ) := by
    rw [infoRate_eq_inv_shareRatio, one_div]
    by_cases h0 : maxShare hn (boVec c Γ) ≤ 0
    · exfalso
      have hi : c * pairSumVec n {(⟨0, hn⟩ : Fin n).castSucc} +
          deltaAccessVec Γ {(⟨0, hn⟩ : Fin n).castSucc} ≤ maxShare hn (boVec c Γ) :=
        single_le_maxShare hn (boVec c Γ) ⟨0, hn⟩
      rw [pairSumVec_singleton hn ⟨0, hn⟩] at hi
      have hd := (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1
      -- For `n = 1`, `Γ.univ_auth` forces `Γ.auth {0}` (`{0} = Finset.univ`).
      rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
      · have huniv : ({(⟨0, hn⟩ : Fin 1)} : Finset (Fin 1)) = Finset.univ := by
          ext x; fin_cases x; simp
        have hauth0 : Γ.auth {⟨0, hn⟩} := huniv ▸ Γ.univ_auth
        have hproj : projPart ({(⟨0, hn⟩ : Fin 1).castSucc} : Finset (Fin 2)) = {⟨0, hn⟩} := by
          rw [← liftPart_singleton, projPart_liftPart]
        have hd1 : deltaAccessVec Γ {(⟨0, hn⟩ : Fin 1).castSucc} = 1 := by
          unfold deltaAccessVec
          simp only [hproj, hauth0, or_true, ↓reduceIte]
        rw [hd1] at hi; simp at hi; linarith
      · have hpos1 : (1 : ℝ) ≤ ((n - 1 : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
        have hcm : (1 : ℝ) ≤ c * ((n - 1 : Nat) : ℝ) := by nlinarith
        linarith
    · push Not at h0
      have hsr_pos : 0 < shareRatio hn (boVec c Γ) := by
        unfold shareRatio; rw [hs1, div_one]; exact h0
      exact (inv_le_inv₀ hcn_pos hsr_pos).mpr hsr
  exact ⟨hsr, hrate⟩

/-- **Csirmaz (`'97`) Universal Shannon Ceiling (`csirmaz_shannon_upper_bound`):**
For EVERY `n ≥ 1` and EVERY monotone `AccessStructure n`, there exists a Shannon polymatroid
`h ∈ PolymatroidCone (n + 1)` realizing `Γ` with `shareRatio ≤ n` (`infoRate ≥ 1 / n`), proving
that Shannon inequalities alone can NEVER prove a lower bound strictly exceeding `n`. -/
theorem csirmaz_shannon_upper_bound {n : Nat} (hn : 0 < n) (Γ : AccessStructure n) :
    ∃ h : EntropyVec (n + 1), IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ (n : ℝ) ∧ (1 : ℝ) / (n : ℝ) ≤ infoRate hn h := by
  refine ⟨boVec 1 Γ, boVec_isSecretSharingPolymatroid le_rfl Γ, ?_⟩
  simpa using boVec_shareRatio_le hn le_rfl Γ

end CsirmazLowerAndUpper

/-! ## Section 4: Vámos Matroid Ports `V_6` (`BLP '08`, `Metcalf–Burton '11`) & `V_1` (`9/8`) -/

section VamosSecretSharingPorts

/-- Involution swapping middle element `2` and end element `7` of `vamosMatroid` so that the
middle-element port `V_6` has its secret at `secretIdx 7 = 7`. -/
def swap27 : Equiv.Perm (Fin 8) := Equiv.swap 2 7

/-- **Vámos Middle-Element Port `V_6` (`vamosV6Access`):**
Induced directly by `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid` at middle element `2`
(transported to `secretIdx 7 = 7` via `swap27`). -/
def vamosV6Access : AccessStructure 7 where
  auth := fun X =>
    vamosMatroid.rankOf ((liftPart X ∪ {secretIdx 7}).image swap27) =
      vamosMatroid.rankOf ((liftPart X).image swap27)
  not_empty := by
    rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]; decide
  univ_auth := by
    rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]; decide
  mono := fun {X Y} hXY hX => by
    have hsm := vamosRankVec_isPolymatroid.submod ((liftPart X ∪ {secretIdx 7}).image swap27)
      ((liftPart Y).image swap27)
    have hmo := vamosRankVec_isPolymatroid.mono
      (Finset.image_subset_image (f := swap27)
        (Finset.subset_union_left (s₁ := liftPart Y) (s₂ := {secretIdx 7})))
    have hu : (liftPart X ∪ {secretIdx 7}).image swap27 ∪ (liftPart Y).image swap27 =
        (liftPart Y ∪ {secretIdx 7}).image swap27 := by
      rw [← Finset.image_union]; congr 1; ext a; simp only [Finset.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Finset.map_subset_map.mpr hXY h)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    have hi : (liftPart X ∪ {secretIdx 7}).image swap27 ∩ (liftPart Y).image swap27 =
        (liftPart X).image swap27 := by
      rw [← Finset.image_inter _ _ swap27.injective]; congr 1
      ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h | rfl, h2⟩
        · exact h
        · exact absurd h2 (secretIdx_notMem_liftPart Y)
      · intro h; exact ⟨Or.inl h, Finset.map_subset_map.mpr hXY h⟩
    rw [hu, hi] at hsm
    dsimp only [vamosRankVec] at hsm hmo
    have hX' : (vamosMatroid.rankOf ((liftPart X ∪ {secretIdx 7}).image swap27) : ℝ) =
        (vamosMatroid.rankOf ((liftPart X).image swap27) : ℝ) := by exact_mod_cast hX
    have heqR : (vamosMatroid.rankOf ((liftPart Y ∪ {secretIdx 7}).image swap27) : ℝ) =
        (vamosMatroid.rankOf ((liftPart Y).image swap27) : ℝ) := by linarith
    exact_mod_cast heqR

/-- Computable characterization of `vamosV6Access.auth X`. -/
theorem vamosV6Access_auth_iff (X : Finset (Fin 7)) :
    vamosV6Access.auth X ↔
      vamosRankFormula ((liftPart X ∪ {secretIdx 7}).image swap27) =
        vamosRankFormula ((liftPart X).image swap27) := by
  unfold vamosV6Access; dsimp only
  rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]

/-- **Vámos End-Element Port `V_1` (`vamosV1Access`):**
Induced directly by `PNP.AHKChowRingAndBrandenIngletonCore.vamosMatroid` at end element
`secretIdx 7 = 7`. -/
def vamosV1Access : AccessStructure 7 where
  auth := fun X =>
    vamosMatroid.rankOf (liftPart X ∪ {secretIdx 7}) = vamosMatroid.rankOf (liftPart X)
  not_empty := by
    rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]; decide
  univ_auth := by
    rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]; decide
  mono := fun {X Y} hXY hX => by
    have hsm := vamosRankVec_isPolymatroid.submod (liftPart X ∪ {secretIdx 7}) (liftPart Y)
    have hmo := vamosRankVec_isPolymatroid.mono
      (Finset.subset_union_left (s₁ := liftPart Y) (s₂ := {secretIdx 7}))
    have hu : (liftPart X ∪ {secretIdx 7}) ∪ liftPart Y = liftPart Y ∪ {secretIdx 7} := by
      ext a; simp only [Finset.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (Finset.map_subset_map.mpr hXY h)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    have hi : (liftPart X ∪ {secretIdx 7}) ∩ liftPart Y = liftPart X := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h | rfl, h2⟩
        · exact h
        · exact absurd h2 (secretIdx_notMem_liftPart Y)
      · intro h; exact ⟨Or.inl h, Finset.map_subset_map.mpr hXY h⟩
    rw [hu, hi] at hsm
    dsimp only [vamosRankVec] at hsm hmo
    have hX' : (vamosMatroid.rankOf (liftPart X ∪ {secretIdx 7}) : ℝ) =
        (vamosMatroid.rankOf (liftPart X) : ℝ) := by exact_mod_cast hX
    have heqR : (vamosMatroid.rankOf (liftPart Y ∪ {secretIdx 7}) : ℝ) =
        (vamosMatroid.rankOf (liftPart Y) : ℝ) := by linarith
    exact_mod_cast heqR

/-- Computable characterization of `vamosV1Access.auth X`. -/
theorem vamosV1Access_auth_iff (X : Finset (Fin 7)) :
    vamosV1Access.auth X ↔
      vamosRankFormula (liftPart X ∪ {secretIdx 7}) = vamosRankFormula (liftPart X) := by
  unfold vamosV1Access; dsimp only
  rw [vamosMatroid_rankOf_eq_formula, vamosMatroid_rankOf_eq_formula]

-- Helper reducing `h S` for a normalized `IsSecretSharingPolymatroid` when `7 ∈ S`.
private lemma ss_norm_auth {Γ : AccessStructure 7} {h : EntropyVec 8}
    (hss : IsSecretSharingPolymatroid Γ h) (S : Finset (Fin 8)) (X : Finset (Fin 7))
    (hSX : S = liftPart X ∪ {secretIdx 7}) (hauth : Γ.auth X) :
    h S = h (liftPart X) := by
  rw [hSX]; exact hss.reconstruct X hauth

private lemma ss_norm_unauth {Γ : AccessStructure 7} {h : EntropyVec 8}
    (hss : IsSecretSharingPolymatroid Γ h) (h1 : h {secretIdx 7} = 1)
    (S : Finset (Fin 8)) (X : Finset (Fin 7))
    (hSX : S = liftPart X ∪ {secretIdx 7}) (hun : ¬ Γ.auth X) :
    h S = h (liftPart X) + 1 := by
  rw [hSX, hss.secrecy X hun, h1]

-- Helper proving every relevant-share bound for `V_6` and `V_1` normalized polymatroids.
private lemma v6_core_bounds {h : EntropyVec 8} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV6Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hs0 : h {0} ≤ σ) (hs1 : h {1} ≤ σ) (hs3 : h {3} ≤ σ) :
    (10 : ℝ) ≤ 9 * σ ∧ (19 : ℝ) ≤ 17 * σ := by
  have hpm := hss.isPolymatroid
  have rA : ∀ (S : Finset (Fin 8)) (X : Finset (Fin 7)),
      S = liftPart X ∪ {secretIdx 7} →
      vamosRankFormula ((liftPart X ∪ {secretIdx 7}).image swap27) =
        vamosRankFormula ((liftPart X).image swap27) →
      h S = h (liftPart X) := fun S X hSX hc =>
    ss_norm_auth hss S X hSX ((vamosV6Access_auth_iff X).mpr hc)
  have rU : ∀ (S : Finset (Fin 8)) (X : Finset (Fin 7)),
      S = liftPart X ∪ {secretIdx 7} →
      vamosRankFormula ((liftPart X ∪ {secretIdx 7}).image swap27) ≠
        vamosRankFormula ((liftPart X).image swap27) →
      h S = h (liftPart X) + 1 := fun S X hSX hc =>
    ss_norm_unauth hss h1 S X hSX (fun ha => hc ((vamosV6Access_auth_iff X).mp ha))
  -- Exact port reductions for every subset containing `7` that appears in the `V_6` certificates:
  have e37 : h {3, 7} = h {3} + 1 := by
    have := rU {3, 7} {3} (by decide) (by decide); simpa [liftPart] using this
  have e0137 : h {0, 1, 3, 7} = h {0, 1, 3} := by
    have := rA {0, 1, 3, 7} {0, 1, 3} (by decide) (by decide)
    simpa [show liftPart ({0, 1, 3} : Finset (Fin 7)) = {0, 1, 3} by decide] using this
  have e3457 : h {3, 4, 5, 7} = h {3, 4, 5} := by
    have := rA {3, 4, 5, 7} {3, 4, 5} (by decide) (by decide)
    simpa [show liftPart ({3, 4, 5} : Finset (Fin 7)) = {3, 4, 5} by decide] using this
  have e2367 : h {2, 3, 6, 7} = h {2, 3, 6} := by
    have := rA {2, 3, 6, 7} {2, 3, 6} (by decide) (by decide)
    simpa [show liftPart ({2, 3, 6} : Finset (Fin 7)) = {2, 3, 6} by decide] using this
  have e01457 : h {0, 1, 4, 5, 7} = h {0, 1, 4, 5} + 1 := by
    have := rU {0, 1, 4, 5, 7} {0, 1, 4, 5} (by decide) (by decide)
    simpa [show liftPart ({0, 1, 4, 5} : Finset (Fin 7)) = {0, 1, 4, 5} by decide] using this
  have e24567 : h {2, 4, 5, 6, 7} = h {2, 4, 5, 6} + 1 := by
    have := rU {2, 4, 5, 6, 7} {2, 4, 5, 6} (by decide) (by decide)
    simpa [show liftPart ({2, 4, 5, 6} : Finset (Fin 7)) = {2, 4, 5, 6} by decide] using this
  have e013457 : h {0, 1, 3, 4, 5, 7} = h {0, 1, 3, 4, 5} := by
    have := rA {0, 1, 3, 4, 5, 7} {0, 1, 3, 4, 5} (by decide) (by decide)
    simpa [show liftPart ({0, 1, 3, 4, 5} : Finset (Fin 7)) = {0, 1, 3, 4, 5} by decide] using this
  have e234567 : h {2, 3, 4, 5, 6, 7} = h {2, 3, 4, 5, 6} := by
    have := rA {2, 3, 4, 5, 6, 7} {2, 3, 4, 5, 6} (by decide) (by decide)
    simpa [show liftPart ({2, 3, 4, 5, 6} : Finset (Fin 7)) = {2, 3, 4, 5, 6} by decide] using this
  have e4567 : h {4, 5, 6, 7} = h {4, 5, 6} + 1 := by
    have := rU {4, 5, 6, 7} {4, 5, 6} (by decide) (by decide)
    simpa [show liftPart ({4, 5, 6} : Finset (Fin 7)) = {4, 5, 6} by decide] using this
  have e04567 : h {0, 4, 5, 6, 7} = h {0, 4, 5, 6} := by
    have := rA {0, 4, 5, 6, 7} {0, 4, 5, 6} (by decide) (by decide)
    simpa [show liftPart ({0, 4, 5, 6} : Finset (Fin 7)) = {0, 4, 5, 6} by decide] using this
  have e0267 : h {0, 2, 6, 7} = h {0, 2, 6} + 1 := by
    have := rU {0, 2, 6, 7} {0, 2, 6} (by decide) (by decide)
    simpa [show liftPart ({0, 2, 6} : Finset (Fin 7)) = {0, 2, 6} by decide] using this
  have e1267 : h {1, 2, 6, 7} = h {1, 2, 6} + 1 := by
    have := rU {1, 2, 6, 7} {1, 2, 6} (by decide) (by decide)
    simpa [show liftPart ({1, 2, 6} : Finset (Fin 7)) = {1, 2, 6} by decide] using this
  have e01267 : h {0, 1, 2, 6, 7} = h {0, 1, 2, 6} := by
    have := rA {0, 1, 2, 6, 7} {0, 1, 2, 6} (by decide) (by decide)
    simpa [show liftPart ({0, 1, 2, 6} : Finset (Fin 7)) = {0, 1, 2, 6} by decide] using this
  -- Shared Shannon polymatroid inequalities (`mono` & `submod`):
  have m1 : h {0, 1, 4, 5, 7} ≤ h {0, 1, 3, 4, 5, 7} := hpm.mono (by decide)
  have m2 : h {2, 4, 5, 6, 7} ≤ h {2, 3, 4, 5, 6, 7} := hpm.mono (by decide)
  have m3 : h {0, 4, 5} ≤ h {0, 1, 4, 5} := hpm.mono (by decide)
  have m4 : h {4, 5, 6, 7} ≤ h {0, 4, 5, 6, 7} := hpm.mono (by decide)
  have m5 : h {0, 2, 6, 7} ≤ h {0, 1, 2, 6, 7} := hpm.mono (by decide)
  have m6 : h {1, 2, 6, 7} ≤ h {0, 1, 2, 6, 7} := hpm.mono (by decide)
  have s1 : h {0, 4, 5, 6} + h {4, 5} ≤ h {0, 4, 5} + h {4, 5, 6} := by
    have := hpm.submod {0, 4, 5} {4, 5, 6}
    rwa [show ({0, 4, 5} : Finset (Fin 8)) ∪ {4, 5, 6} = {0, 4, 5, 6} by decide,
      show ({0, 4, 5} : Finset (Fin 8)) ∩ {4, 5, 6} = {4, 5} by decide] at this
  have s2 : h {0, 1, 2, 6} + h {2, 6} ≤ h {0, 2, 6} + h {1, 2, 6} := by
    have := hpm.submod {0, 2, 6} {1, 2, 6}
    rwa [show ({0, 2, 6} : Finset (Fin 8)) ∪ {1, 2, 6} = {0, 1, 2, 6} by decide,
      show ({0, 2, 6} : Finset (Fin 8)) ∩ {1, 2, 6} = {2, 6} by decide] at this
  have s3 : h {0, 1, 3} + h ∅ ≤ h {3} + h {0, 1} := by
    have := hpm.submod {3} {0, 1}
    rwa [show ({3} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 3} by decide,
      show ({3} : Finset (Fin 8)) ∩ {0, 1} = ∅ by decide] at this
  have s4 : h {3, 4, 5} + h ∅ ≤ h {3} + h {4, 5} := by
    have := hpm.submod {3} {4, 5}
    rwa [show ({3} : Finset (Fin 8)) ∪ {4, 5} = {3, 4, 5} by decide,
      show ({3} : Finset (Fin 8)) ∩ {4, 5} = ∅ by decide] at this
  have s5 : h {2, 3, 6} + h ∅ ≤ h {3} + h {2, 6} := by
    have := hpm.submod {3} {2, 6}
    rwa [show ({3} : Finset (Fin 8)) ∪ {2, 6} = {2, 3, 6} by decide,
      show ({3} : Finset (Fin 8)) ∩ {2, 6} = ∅ by decide] at this
  have s6 : h {0, 1} + h ∅ ≤ h {0} + h {1} := by
    have := hpm.submod {0} {1}
    rwa [show ({0} : Finset (Fin 8)) ∪ {1} = {0, 1} by decide,
      show ({0} : Finset (Fin 8)) ∩ {1} = ∅ by decide] at this
  have h0 : h ∅ = 0 := hpm.empty_eq
  -- Non-Shannon inputs: `ZY` (`BLP '08`) and `M_2^(C)` (`Metcalf–Burton '11`) on `(B2, B4, B1∪s, B3)`!
  have hzy := zhangYeung_ineq_almostEntropic halm {0, 1} {2, 6} {3, 7} {4, 5}
  have hmc := matusC_ineq_almostEntropic 2 halm {0, 1} {2, 6} {3, 7} {4, 5}
  unfold zhangYeungExpr ingletonExpr condMutualInfo mutualInfo at hzy
  unfold matusCExpr ingletonExpr condMutualInfo mutualInfo at hmc
  have hu_a : ({3, 7} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 3, 7} := by decide
  have hu_b : ({4, 5} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 4, 5} := by decide
  have hu_c : ({3, 7} : Finset (Fin 8)) ∪ {4, 5} ∪ {0, 1} = {0, 1, 3, 4, 5, 7} := by decide
  have hu_d : ({3, 7} : Finset (Fin 8)) ∪ {2, 6} = {2, 3, 6, 7} := by decide
  have hu_e : ({4, 5} : Finset (Fin 8)) ∪ {2, 6} = {2, 4, 5, 6} := by decide
  have hu_f : ({3, 7} : Finset (Fin 8)) ∪ {4, 5} ∪ {2, 6} = {2, 3, 4, 5, 6, 7} := by decide
  have hu_g : ({0, 1} : Finset (Fin 8)) ∪ {2, 6} = {0, 1, 2, 6} := by decide
  have hu_h : ({3, 7} : Finset (Fin 8)) ∪ {4, 5} = {3, 4, 5, 7} := by decide
  have hu_i : ({0, 1} : Finset (Fin 8)) ∪ {4, 5} = {0, 1, 4, 5} := by decide
  have hu_j : ({0, 1} : Finset (Fin 8)) ∪ {3, 7} ∪ {4, 5} = {0, 1, 3, 4, 5, 7} := by decide
  have hu_k : ({0, 1} : Finset (Fin 8)) ∪ {3, 7} = {0, 1, 3, 7} := by decide
  have hu_l : ({4, 5} : Finset (Fin 8)) ∪ {3, 7} = {3, 4, 5, 7} := by decide
  have hu_m : ({0, 1} : Finset (Fin 8)) ∪ {4, 5} ∪ {3, 7} = {0, 1, 3, 4, 5, 7} := by decide
  rw [hu_c, hu_f, hu_j, hu_m, hu_a, hu_b, hu_d, hu_e, hu_g, hu_h, hu_i, hu_k, hu_l] at hzy hmc
  simp only [e37, e0137, e3457, e2367, e01457, e24567, e013457, e234567, e4567, e04567, e0267,
    e1267, e01267, h0] at hzy hmc m1 m2 m3 m4 m5 m6 s1 s2 s3 s4 s5 s6
  norm_num at hmc
  exact ⟨by linarith, by linarith⟩

/-- **`BLP '08` & `Metcalf–Burton '11` Lower Bounds on Vámos Port `V_6`
(`vamosV6_nonshannon_bounds`):**
For EVERY almost-entropic secret-sharing realization `h ∈ AlmostEntropicCone 8` of the middle
Vámos port `vamosV6Access`:
- (`BLP '08`, `doi:10.1007/978-3-540-78524-8_12`) `10 / 9 ≤ shareRatio` (`infoRate ≤ 9 / 10`);
- (`Metcalf–Burton '11`, `doi:10.1016/j.disc.2011.01.003`)
  `19 / 17 ≤ shareRatio` (`infoRate ≤ 17 / 19`). -/
theorem vamosV6_nonshannon_bounds {h : EntropyVec 8} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV6Access h) :
    ((10 : ℝ) / 9 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 9 / 10) ∧
    ((19 : ℝ) / 17 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 17 / 19) := by
  have hnorm := normalize_secretSharing (by omega : 0 < 7) hss
  rcases hnorm with ⟨hss', h1, hsr_eq, hir_eq, hle, halm_fn⟩
  have hcore := v6_core_bounds (halm_fn halm) hss' h1 (hle 0) (hle 1) (hle 3)
  have hsr10 : (10 : ℝ) / 9 ≤ shareRatio (by omega) h := by linarith [hcore.1]
  have hsr19 : (19 : ℝ) / 17 ≤ shareRatio (by omega) h := by linarith [hcore.2]
  have hmax_pos : 0 < maxShare (by omega) h := by
    have : 0 < shareRatio (by omega) h := by linarith
    unfold shareRatio at this
    exact (div_pos_iff_of_pos_right hss.secret_pos).mp this
  have hir10 : infoRate (by omega) h ≤ 9 / 10 := by
    have hinv : (9 : ℝ) / 10 = ((10 : ℝ) / 9)⁻¹ := by norm_num
    rw [hinv]
    exact (infoRate_le_iff_le_shareRatio (by omega) h hss.secret_pos hmax_pos
      (by norm_num)).mpr hsr10
  have hir19 : infoRate (by omega) h ≤ 17 / 19 := by
    have hinv : (17 : ℝ) / 19 = ((19 : ℝ) / 17)⁻¹ := by norm_num
    rw [hinv]
    exact (infoRate_le_iff_le_shareRatio (by omega) h hss.secret_pos hmax_pos
      (by norm_num)).mpr hsr19
  exact ⟨⟨hsr10, hir10⟩, ⟨hsr19, hir19⟩⟩

-- The `16` automorphisms of `vamosMatroid` fixing `secretIdx 7 = 7` (hence fixing `6`):
-- generated by swapping `(0,1)`, `(2,3)`, `(4,5)`, and `({2,3},{4,5})`.
private def v1AutFun (g : Fin 16) (x : Fin 8) : Fin 8 :=
  let s01 := (g.1 / 8) % 2 == 1
  let s23 := (g.1 / 4) % 2 == 1
  let s45 := (g.1 / 2) % 2 == 1
  let smid := g.1 % 2 == 1
  let y : Fin 8 :=
    match x.1 with
    | 0 => if s01 then 1 else 0
    | 1 => if s01 then 0 else 1
    | 2 => if s23 then 3 else 2
    | 3 => if s23 then 2 else 3
    | 4 => if s45 then 5 else 4
    | 5 => if s45 then 4 else 5
    | 6 => 6
    | _ => 7
  if smid then
    match y.1 with
    | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | _ => y
  else y

private def v1AutComp (a b : Fin 16) : Fin 16 :=
  -- Find `c : Fin 16` with `v1AutFun a (v1AutFun b x) = v1AutFun c x` for all `x : Fin 8`.
  let s01 := ((a.1 / 8) % 2 + (b.1 / 8) % 2) % 2
  let b_mid := b.1 % 2
  let a23 := (a.1 / 4) % 2
  let a45 := (a.1 / 2) % 2
  let b23 := (b.1 / 4) % 2
  let b45 := (b.1 / 2) % 2
  let c23 := (if b_mid = 1 then (a45 + b23) % 2 else (a23 + b23) % 2)
  let c45 := (if b_mid = 1 then (a23 + b45) % 2 else (a45 + b45) % 2)
  let cmid := (a.1 % 2 + b_mid) % 2
  ⟨s01 * 8 + c23 * 4 + c45 * 2 + cmid, by
    have h1 : s01 < 2 := Nat.mod_lt _ (by omega)
    have h2 : c23 < 2 := by dsimp only [c23]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h3 : c45 < 2 := by dsimp only [c45]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h4 : cmid < 2 := Nat.mod_lt _ (by omega)
    omega⟩

private lemma v1Aut_spec_decide :
    (∀ g : Fin 16, v1AutFun g 7 = 7) ∧
    (∀ a b : Fin 16, ∀ x : Fin 8, v1AutFun a (v1AutFun b x) = v1AutFun (v1AutComp a b) x) ∧
    (∀ b : Fin 16, ∀ c : Fin 16, ∃ a : Fin 16, v1AutComp a b = c) ∧
    (∀ g : Fin 16, ∀ x y : Fin 8, v1AutFun g x = v1AutFun g y → x = y) ∧
    (∀ x : Fin 8, v1AutFun 0 x = x) := by
  decide

private def v1NBList : List (Finset (Fin 8)) :=
  [{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}]

private lemma v1Aut_nb_closed_decide :
    ∀ g : Fin 16, ∀ B ∈ v1NBList, B.image (v1AutFun g) ∈ v1NBList := by
  intro g B hB
  simp only [v1NBList, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl <;> (fin_cases g <;> decide)

private lemma v1Aut_preserves_vamosRank_decide (g : Fin 16) (S : Finset (Fin 8)) :
    vamosRankFormula (S.image (v1AutFun g)) = vamosRankFormula S := by
  have hcard : (S.image (v1AutFun g)).card = S.card :=
    Finset.card_image_of_injective S (v1Aut_spec_decide.2.2.2.1 g)
  have hnb_iff : S.image (v1AutFun g) ∈ v1NBList ↔ S ∈ v1NBList := by
    constructor
    · intro hmem
      obtain ⟨a, ha⟩ := v1Aut_spec_decide.2.2.1 g 0
      have hback : (S.image (v1AutFun g)).image (v1AutFun a) = S := by
        rw [Finset.image_image]
        have hid : (v1AutFun a ∘ v1AutFun g) = id := by
          funext x; dsimp only [Function.comp_apply, id_eq]
          rw [v1Aut_spec_decide.2.1 a g x, ha, v1Aut_spec_decide.2.2.2.2 x]
        rw [hid, Finset.image_id]
      rw [← hback]; exact v1Aut_nb_closed_decide a _ hmem
    · intro hmem; exact v1Aut_nb_closed_decide g S hmem
  have hmem_iff : ∀ X : Finset (Fin 8), X ∈ v1NBList ↔
      (X = {0, 1, 2, 3} ∨ X = {0, 1, 4, 5} ∨ X = {2, 3, 4, 5} ∨
       X = {2, 3, 6, 7} ∨ X = {4, 5, 6, 7}) := fun X => by
    simp [v1NBList]
  by_cases hc : S.card ≤ 3
  · simp only [vamosRankFormula, hc, ↓reduceIte, hcard]
  · have hc' : ¬ (S.image (v1AutFun g)).card ≤ 3 := hcard ▸ hc
    by_cases hnb : S ∈ v1NBList
    · have h1 := (hmem_iff S).mp hnb
      have h2 := (hmem_iff (S.image (v1AutFun g))).mp (hnb_iff.mpr hnb)
      simp only [vamosRankFormula, hc, hc', h1, h2, ↓reduceIte]
    · have h1 := mt (hmem_iff S).mpr hnb
      have h2 := mt (hmem_iff (S.image (v1AutFun g))).mpr (mt hnb_iff.mp hnb)
      simp only [vamosRankFormula, hc, hc', h1, h2, ↓reduceIte]

/-- The `16`-automorphism average `avgV1 h S := (1 / 16) * ∑_{g : Fin 16} h (S.image (v1AutFun g))`
symmetrizing any `8`-variable entropy vector over the stabilizer of `7` in `Aut(V_8)`. -/
noncomputable def avgV1 (h : EntropyVec 8) : EntropyVec 8 :=
  fun S => (1 / 16 : ℝ) * ∑ g : Fin 16, h (S.image (v1AutFun g))

private lemma avgV1_mem_almostEntropic {h : EntropyVec 8} (halm : h ∈ AlmostEntropicCone 8) :
    avgV1 h ∈ AlmostEntropicCone 8 := by
  have hterm : ∀ g : Fin 16, (fun S : Finset (Fin 8) => h (S.image (v1AutFun g))) ∈
      AlmostEntropicCone 8 := fun g => by
    have heq : (fun S : Finset (Fin 8) => h (S.image (v1AutFun g))) =
        pullbackVec h (fun i => {v1AutFun g i}) := by
      funext S; unfold pullbackVec; congr 1; ext x; simp [eq_comm]
    rw [heq]; exact pullback_mem_almostEntropic halm _
  have hsum : ∀ (G : Finset (Fin 16)),
      (fun S : Finset (Fin 8) => ∑ g ∈ G, h (S.image (v1AutFun g))) ∈ AlmostEntropicCone 8 := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
        have h0 : (fun S : Finset (Fin 8) => ∑ g ∈ (∅ : Finset (Fin 16)),
            h (S.image (v1AutFun g))) = 0 := by
          funext S; simp
        rw [h0]; exact entropicRegion_subset_almostEntropic 8 (zero_mem_entropicRegion 8)
    | @insert a s ha ih =>
        have hadd : (fun S : Finset (Fin 8) => ∑ g ∈ insert a s, h (S.image (v1AutFun g))) =
            fun S => h (S.image (v1AutFun a)) + ∑ g ∈ s, h (S.image (v1AutFun g)) := by
          funext S; exact Finset.sum_insert ha
        rw [hadd]; exact add_mem_almostEntropic (hterm a) ih
  exact smul_mem_almostEntropic (hsum Finset.univ) (by norm_num)

private lemma avgV1_perm_inv (h : EntropyVec 8) (b : Fin 16) (S : Finset (Fin 8)) :
    avgV1 h (S.image (v1AutFun b)) = avgV1 h S := by
  unfold avgV1; congr 1
  have hbij : Function.Bijective (fun a : Fin 16 => v1AutComp a b) := by
    have hsurj : Function.Surjective (fun a : Fin 16 => v1AutComp a b) :=
      v1Aut_spec_decide.2.2.1 b
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : Fin 16 ≃ Fin 16 := Equiv.ofBijective _ hbij
  rw [← Equiv.sum_comp e (fun c : Fin 16 => h (S.image (v1AutFun c)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; rw [Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  exact v1Aut_spec_decide.2.1 a b x

private lemma avgV1_isSS {h : EntropyVec 8}
    (hss : IsSecretSharingPolymatroid vamosV1Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hσ : ∀ i : Fin 7, h {i.castSucc} ≤ σ) :
    IsSecretSharingPolymatroid vamosV1Access (avgV1 h) ∧
      avgV1 h {secretIdx 7} = 1 ∧
      ∀ i : Fin 7, avgV1 h {i.castSucc} ≤ σ := by
  have hterm_pm : ∀ g : Fin 16, IsPolymatroid (fun S => h (S.image (v1AutFun g))) := fun g => by
    have hinj := v1Aut_spec_decide.2.2.2.1 g
    exact
      { empty_eq := by simp [hss.isPolymatroid.empty_eq]
        mono := fun hST => hss.isPolymatroid.mono (Finset.image_subset_image hST)
        submod := fun S T => by
          rw [Finset.image_union, Finset.image_inter _ _ hinj]
          exact hss.isPolymatroid.submod _ _ }
  have hpm : IsPolymatroid (avgV1 h) :=
    { empty_eq := by unfold avgV1; simp [hss.isPolymatroid.empty_eq]
      mono := fun hST => by
        unfold avgV1
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun g _ => (hterm_pm g).mono hST) (by norm_num)
      submod := fun S T => by
        unfold avgV1
        have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (hterm_pm g).submod S T
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
        linarith }
  have hs1 : avgV1 h {secretIdx 7} = 1 := by
    unfold avgV1
    have h7 : ∀ g : Fin 16, ({secretIdx 7} : Finset (Fin 8)).image (v1AutFun g) = {secretIdx 7} := by
      intro g; rw [Finset.image_singleton]; congr 1; exact v1Aut_spec_decide.1 g
    simp_rw [h7, h1]; norm_num
  have hfix7 : ∀ g : Fin 16, v1AutFun g (secretIdx 7) = secretIdx 7 := fun g =>
    v1Aut_spec_decide.1 g
  -- Each `v1AutFun g` preserves `liftPart` and `vamosV1Access.auth`!
  have hpart_map : ∀ (g : Fin 16) (X : Finset (Fin 7)),
      ∃ Y : Finset (Fin 7), (liftPart X).image (v1AutFun g) = liftPart Y ∧
        (vamosV1Access.auth Y ↔ vamosV1Access.auth X) := by
    intro g X
    let Y := projPart ((liftPart X).image (v1AutFun g))
    have h7not : secretIdx 7 ∉ (liftPart X).image (v1AutFun g) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨x, hx, hgx⟩
      have hx7 : x = secretIdx 7 :=
        v1Aut_spec_decide.2.2.2.1 g x (secretIdx 7) (hgx.trans (hfix7 g).symm)
      exact secretIdx_notMem_liftPart X (hx7 ▸ hx)
    have hY_eq : (liftPart X).image (v1AutFun g) = liftPart Y := by
      ext z
      refine Fin.lastCases ?_ (fun i => ?_) z
      · simp only [show Fin.last 7 = secretIdx 7 from rfl, h7not, secretIdx_notMem_liftPart]
      · simp [Y, liftPart, projPart]
    have hauth : vamosV1Access.auth Y ↔ vamosV1Access.auth X := by
      rw [vamosV1Access_auth_iff, vamosV1Access_auth_iff, ← hY_eq]
      have hu : (liftPart X).image (v1AutFun g) ∪ {secretIdx 7} =
          (liftPart X ∪ {secretIdx 7}).image (v1AutFun g) := by
        rw [Finset.image_union, Finset.image_singleton, hfix7 g]
      rw [hu, v1Aut_preserves_vamosRank_decide g, v1Aut_preserves_vamosRank_decide g]
    exact ⟨Y, hY_eq, hauth⟩
  have hss_avg : IsSecretSharingPolymatroid vamosV1Access (avgV1 h) :=
    { isPolymatroid := hpm
      secret_pos := by rw [hs1]; norm_num
      reconstruct := fun X hX => by
        unfold avgV1; congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        obtain ⟨Y, hY, hauth⟩ := hpart_map g X
        rw [Finset.image_union, Finset.image_singleton, hfix7 g, hY]
        exact hss.reconstruct Y (hauth.mpr hX)
      secrecy := fun X hX => by
        rw [hs1]; unfold avgV1
        have hstep : ∀ g : Fin 16,
            h ((liftPart X ∪ {secretIdx 7}).image (v1AutFun g)) =
              h ((liftPart X).image (v1AutFun g)) + 1 := fun g => by
          obtain ⟨Y, hY, hauth⟩ := hpart_map g X
          rw [Finset.image_union, Finset.image_singleton, hfix7 g, hY]
          rw [hss.secrecy Y (fun hY' => hX (hauth.mp hY')), h1]
        simp_rw [hstep, Finset.sum_add_distrib]
        norm_num; ring }
  have hle_avg : ∀ i : Fin 7, avgV1 h {i.castSucc} ≤ σ := by
    intro i; unfold avgV1
    have hterm : ∀ g : Fin 16, h (({i.castSucc} : Finset (Fin 8)).image (v1AutFun g)) ≤ σ := by
      intro g; rw [Finset.image_singleton]
      have hne : v1AutFun g i.castSucc ≠ secretIdx 7 := fun heq =>
        castSucc_ne_secretIdx i (v1Aut_spec_decide.2.2.2.1 g _ _ (heq.trans (hfix7 g).symm))
      have hlt : (v1AutFun g i.castSucc).1 < 7 := by
        have := (v1AutFun g i.castSucc).2
        have hne' : (v1AutFun g i.castSucc).1 ≠ 7 := fun h => hne (Fin.ext h)
        omega
      let j : Fin 7 := ⟨(v1AutFun g i.castSucc).1, hlt⟩
      have hj : j.castSucc = v1AutFun g i.castSucc := Fin.ext rfl
      rw [← hj]; exact hσ j
    have hsum : ∑ g : Fin 16, h (({i.castSucc} : Finset (Fin 8)).image (v1AutFun g)) ≤ 16 * σ := by
      calc ∑ g : Fin 16, h (({i.castSucc} : Finset (Fin 8)).image (v1AutFun g))
          ≤ ∑ _g : Fin 16, σ := Finset.sum_le_sum fun g _ => hterm g
        _ = 16 * σ := by simp
    linarith
  exact ⟨hss_avg, hs1, hle_avg⟩

-- Exact `22`-inequality Zhang–Yeung certificate on the `16`-automorphism-averaged `h̄ = avgV1 h`
-- establishing `9 ≤ 8 * σ` (`σ ≥ 9/8`, `ρ ≤ 8/9`) on the Vámos end-element port `V_1`!
private lemma v1_averaged_9_8 {h : EntropyVec 8} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV1Access h) (h1 : h {secretIdx 7} = 1)
    {σ : ℝ} (hσ : ∀ i : Fin 7, h {i.castSucc} ≤ σ) : (9 : ℝ) ≤ 8 * σ := by
  let hb := avgV1 h
  have hbalm : hb ∈ AlmostEntropicCone 8 := avgV1_mem_almostEntropic halm
  obtain ⟨hbss, hb1, hbσ⟩ := avgV1_isSS hss h1 hσ
  have hpm := hbss.isPolymatroid
  have h0 : hb ∅ = 0 := hpm.empty_eq
  -- Helper for orbit equality via `avgV1_perm_inv`.
  have orb : ∀ (S T : Finset (Fin 8)) (g : Fin 16), S.image (v1AutFun g) = T → hb S = hb T :=
    fun S T g heq => by rw [← heq]; exact (avgV1_perm_inv h g S).symm
  -- Helper for secret-sharing reductions on `hb`.
  have rA : ∀ (S : Finset (Fin 8)) (X : Finset (Fin 7)),
      S = liftPart X ∪ {secretIdx 7} →
      vamosRankFormula (liftPart X ∪ {secretIdx 7}) = vamosRankFormula (liftPart X) →
      hb S = hb (liftPart X) := fun S X hSX hc =>
    ss_norm_auth hbss S X hSX ((vamosV1Access_auth_iff X).mpr hc)
  have rU : ∀ (S : Finset (Fin 8)) (X : Finset (Fin 7)),
      S = liftPart X ∪ {secretIdx 7} →
      vamosRankFormula (liftPart X ∪ {secretIdx 7}) ≠ vamosRankFormula (liftPart X) →
      hb S = hb (liftPart X) + 1 := fun S X hSX hc =>
    ss_norm_unauth hbss hb1 S X hSX (fun ha => hc ((vamosV1Access_auth_iff X).mp ha))
  -- All 24 secret-containing set reductions:
  have u67 : hb {6, 7} = hb {6} + 1 := by
    simpa [liftPart] using rU {6, 7} {6} (by decide) (by decide)
  have u0167 : hb {0, 1, 6, 7} = hb {0, 1, 6} + 1 := by
    simpa [show liftPart ({0, 1, 6} : Finset (Fin 7)) = {0, 1, 6} by decide] using
      rU {0, 1, 6, 7} {0, 1, 6} (by decide) (by decide)
  have u1367 : hb {1, 3, 6, 7} = hb {1, 3, 6} + 1 := by
    simpa [show liftPart ({1, 3, 6} : Finset (Fin 7)) = {1, 3, 6} by decide] using
      rU {1, 3, 6, 7} {1, 3, 6} (by decide) (by decide)
  have a2367 : hb {2, 3, 6, 7} = hb {2, 3, 6} := by
    simpa [show liftPart ({2, 3, 6} : Finset (Fin 7)) = {2, 3, 6} by decide] using
      rA {2, 3, 6, 7} {2, 3, 6} (by decide) (by decide)
  have u3467 : hb {3, 4, 6, 7} = hb {3, 4, 6} + 1 := by
    simpa [show liftPart ({3, 4, 6} : Finset (Fin 7)) = {3, 4, 6} by decide] using
      rU {3, 4, 6, 7} {3, 4, 6} (by decide) (by decide)
  have a4567 : hb {4, 5, 6, 7} = hb {4, 5, 6} := by
    simpa [show liftPart ({4, 5, 6} : Finset (Fin 7)) = {4, 5, 6} by decide] using
      rA {4, 5, 6, 7} {4, 5, 6} (by decide) (by decide)
  have a01367 : hb {0, 1, 3, 6, 7} = hb {0, 1, 3, 6} := by
    simpa [show liftPart ({0, 1, 3, 6} : Finset (Fin 7)) = {0, 1, 3, 6} by decide] using
      rA {0, 1, 3, 6, 7} {0, 1, 3, 6} (by decide) (by decide)
  have u01457 : hb {0, 1, 4, 5, 7} = hb {0, 1, 4, 5} + 1 := by
    simpa [show liftPart ({0, 1, 4, 5} : Finset (Fin 7)) = {0, 1, 4, 5} by decide] using
      rU {0, 1, 4, 5, 7} {0, 1, 4, 5} (by decide) (by decide)
  have a03467 : hb {0, 3, 4, 6, 7} = hb {0, 3, 4, 6} := by
    simpa [show liftPart ({0, 3, 4, 6} : Finset (Fin 7)) = {0, 3, 4, 6} by decide] using
      rA {0, 3, 4, 6, 7} {0, 3, 4, 6} (by decide) (by decide)
  have a12367 : hb {1, 2, 3, 6, 7} = hb {1, 2, 3, 6} := by
    simpa [show liftPart ({1, 2, 3, 6} : Finset (Fin 7)) = {1, 2, 3, 6} by decide] using
      rA {1, 2, 3, 6, 7} {1, 2, 3, 6} (by decide) (by decide)
  have u23457 : hb {2, 3, 4, 5, 7} = hb {2, 3, 4, 5} + 1 := by
    simpa [show liftPart ({2, 3, 4, 5} : Finset (Fin 7)) = {2, 3, 4, 5} by decide] using
      rU {2, 3, 4, 5, 7} {2, 3, 4, 5} (by decide) (by decide)
  have a23467 : hb {2, 3, 4, 6, 7} = hb {2, 3, 4, 6} := by
    simpa [show liftPart ({2, 3, 4, 6} : Finset (Fin 7)) = {2, 3, 4, 6} by decide] using
      rA {2, 3, 4, 6, 7} {2, 3, 4, 6} (by decide) (by decide)
  have a012367 : hb {0, 1, 2, 3, 6, 7} = hb {0, 1, 2, 3, 6} := by
    simpa [show liftPart ({0, 1, 2, 3, 6} : Finset (Fin 7)) = {0, 1, 2, 3, 6} by decide] using
      rA {0, 1, 2, 3, 6, 7} {0, 1, 2, 3, 6} (by decide) (by decide)
  have a012457 : hb {0, 1, 2, 4, 5, 7} = hb {0, 1, 2, 4, 5} := by
    simpa [show liftPart ({0, 1, 2, 4, 5} : Finset (Fin 7)) = {0, 1, 2, 4, 5} by decide] using
      rA {0, 1, 2, 4, 5, 7} {0, 1, 2, 4, 5} (by decide) (by decide)
  have a013457 : hb {0, 1, 3, 4, 5, 7} = hb {0, 1, 3, 4, 5} := by
    simpa [show liftPart ({0, 1, 3, 4, 5} : Finset (Fin 7)) = {0, 1, 3, 4, 5} by decide] using
      rA {0, 1, 3, 4, 5, 7} {0, 1, 3, 4, 5} (by decide) (by decide)
  have a014567 : hb {0, 1, 4, 5, 6, 7} = hb {0, 1, 4, 5, 6} := by
    simpa [show liftPart ({0, 1, 4, 5, 6} : Finset (Fin 7)) = {0, 1, 4, 5, 6} by decide] using
      rA {0, 1, 4, 5, 6, 7} {0, 1, 4, 5, 6} (by decide) (by decide)
  have a023457 : hb {0, 2, 3, 4, 5, 7} = hb {0, 2, 3, 4, 5} := by
    simpa [show liftPart ({0, 2, 3, 4, 5} : Finset (Fin 7)) = {0, 2, 3, 4, 5} by decide] using
      rA {0, 2, 3, 4, 5, 7} {0, 2, 3, 4, 5} (by decide) (by decide)
  have a023467 : hb {0, 2, 3, 4, 6, 7} = hb {0, 2, 3, 4, 6} := by
    simpa [show liftPart ({0, 2, 3, 4, 6} : Finset (Fin 7)) = {0, 2, 3, 4, 6} by decide] using
      rA {0, 2, 3, 4, 6, 7} {0, 2, 3, 4, 6} (by decide) (by decide)
  have a234567 : hb {2, 3, 4, 5, 6, 7} = hb {2, 3, 4, 5, 6} := by
    simpa [show liftPart ({2, 3, 4, 5, 6} : Finset (Fin 7)) = {2, 3, 4, 5, 6} by decide] using
      rA {2, 3, 4, 5, 6, 7} {2, 3, 4, 5, 6} (by decide) (by decide)
  have a0123457 : hb {0, 1, 2, 3, 4, 5, 7} = hb {0, 1, 2, 3, 4, 5} := by
    simpa [show liftPart ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5} by decide] using
      rA {0, 1, 2, 3, 4, 5, 7} {0, 1, 2, 3, 4, 5} (by decide) (by decide)
  have a0124567 : hb {0, 1, 2, 4, 5, 6, 7} = hb {0, 1, 2, 4, 5, 6} := by
    simpa [show liftPart ({0, 1, 2, 4, 5, 6} : Finset (Fin 7)) = {0, 1, 2, 4, 5, 6} by decide] using
      rA {0, 1, 2, 4, 5, 6, 7} {0, 1, 2, 4, 5, 6} (by decide) (by decide)
  have a0134567 : hb {0, 1, 3, 4, 5, 6, 7} = hb {0, 1, 3, 4, 5, 6} := by
    simpa [show liftPart ({0, 1, 3, 4, 5, 6} : Finset (Fin 7)) = {0, 1, 3, 4, 5, 6} by decide] using
      rA {0, 1, 3, 4, 5, 6, 7} {0, 1, 3, 4, 5, 6} (by decide) (by decide)
  have a0234567 : hb {0, 2, 3, 4, 5, 6, 7} = hb {0, 2, 3, 4, 5, 6} := by
    simpa [show liftPart ({0, 2, 3, 4, 5, 6} : Finset (Fin 7)) = {0, 2, 3, 4, 5, 6} by decide] using
      rA {0, 2, 3, 4, 5, 6, 7} {0, 2, 3, 4, 5, 6} (by decide) (by decide)
  have aAll : hb {0, 1, 2, 3, 4, 5, 6, 7} = hb {0, 1, 2, 3, 4, 5, 6} := by
    simpa [show liftPart ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
      using rA {0, 1, 2, 3, 4, 5, 6, 7} {0, 1, 2, 3, 4, 5, 6} (by decide) (by decide)
  -- All 26 orbit equalities under `v1AutFun`:
  have o1 : hb {1} = hb {0} := orb _ _ 8 (by decide)
  have o2 : hb {3} = hb {2} := orb _ _ 4 (by decide)
  have o3 : hb {1, 2} = hb {0, 2} := orb _ _ 8 (by decide)
  have o4 : hb {3, 6} = hb {2, 6} := orb _ _ 4 (by decide)
  have o5 : hb {4, 5} = hb {2, 3} := orb _ _ 1 (by decide)
  have o6 : hb {4, 6} = hb {2, 6} := orb _ _ 1 (by decide)
  have o7 : hb {0, 4, 6} = hb {0, 2, 6} := orb _ _ 1 (by decide)
  have o8 : hb {1, 3, 6} = hb {0, 2, 6} := orb _ _ 12 (by decide)
  have o9 : hb {3, 4, 6} = hb {2, 4, 6} := orb _ _ 4 (by decide)
  have o10 : hb {4, 5, 6} = hb {2, 3, 6} := orb _ _ 1 (by decide)
  have o11 : hb {0, 1, 3, 6} = hb {0, 1, 2, 6} := orb _ _ 4 (by decide)
  have o12 : hb {0, 1, 4, 5} = hb {0, 1, 2, 3} := orb _ _ 1 (by decide)
  have o13 : hb {0, 3, 4, 6} = hb {0, 2, 4, 6} := orb _ _ 4 (by decide)
  have o14 : hb {0, 4, 5, 6} = hb {0, 2, 3, 6} := orb _ _ 1 (by decide)
  have o15 : hb {1, 2, 3, 6} = hb {0, 2, 3, 6} := orb _ _ 8 (by decide)
  have o16 : hb {3, 4, 5, 6} = hb {2, 3, 4, 6} := orb _ _ 5 (by decide)
  have o17 : hb {0, 1, 2, 4, 5} = hb {0, 1, 2, 3, 4} := orb _ _ 1 (by decide)
  have o18 : hb {0, 1, 3, 4, 5} = hb {0, 1, 2, 3, 4} := orb _ _ 5 (by decide)
  have o19 : hb {0, 1, 4, 5, 6} = hb {0, 1, 2, 3, 6} := orb _ _ 1 (by decide)
  have o20 : hb {0, 2, 4, 5, 6} = hb {0, 2, 3, 4, 6} := orb _ _ 1 (by decide)
  have o21 : hb {0, 3, 4, 5, 6} = hb {0, 2, 3, 4, 6} := orb _ _ 5 (by decide)
  have o22 : hb {1, 2, 3, 4, 5} = hb {0, 2, 3, 4, 5} := orb _ _ 8 (by decide)
  have o23 : hb {1, 3, 4, 5, 6} = hb {0, 2, 3, 4, 6} := orb _ _ 13 (by decide)
  have o24 : hb {0, 1, 2, 4, 5, 6} = hb {0, 1, 2, 3, 4, 6} := orb _ _ 1 (by decide)
  have o25 : hb {0, 1, 3, 4, 5, 6} = hb {0, 1, 2, 3, 4, 6} := orb _ _ 5 (by decide)
  have o26 : hb {1, 2, 3, 4, 5, 6} = hb {0, 2, 3, 4, 5, 6} := orb _ _ 8 (by decide)
  -- The 17 submodularity inequalities:
  have sm1 : hb {0, 2, 4, 6} + hb {4, 6} ≤ hb {2, 4, 6} + hb {0, 4, 6} := by
    have := hpm.submod {2, 4, 6} {0, 4, 6}
    rwa [show ({2, 4, 6} : Finset (Fin 8)) ∪ {0, 4, 6} = {0, 2, 4, 6} by decide,
      show ({2, 4, 6} : Finset (Fin 8)) ∩ {0, 4, 6} = {4, 6} by decide] at this
  have sm2 : hb {0, 2} + hb ∅ ≤ hb {2} + hb {0} := by
    have := hpm.submod {2} {0}
    rwa [show ({2} : Finset (Fin 8)) ∪ {0} = {0, 2} by decide,
      show ({2} : Finset (Fin 8)) ∩ {0} = ∅ by decide] at this
  have sm3 : hb {0, 1, 2} + hb {1} ≤ hb {1, 2} + hb {0, 1} := by
    have := hpm.submod {1, 2} {0, 1}
    rwa [show ({1, 2} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 2} by decide,
      show ({1, 2} : Finset (Fin 8)) ∩ {0, 1} = {1} by decide] at this
  have sm4 : hb {0, 1, 2, 6} + hb {0, 1} ≤ hb {0, 1, 6} + hb {0, 1, 2} := by
    have := hpm.submod {0, 1, 6} {0, 1, 2}
    rwa [show ({0, 1, 6} : Finset (Fin 8)) ∪ {0, 1, 2} = {0, 1, 2, 6} by decide,
      show ({0, 1, 6} : Finset (Fin 8)) ∩ {0, 1, 2} = {0, 1} by decide] at this
  have sm5 : hb {0, 1, 2, 3, 4, 5, 6} + hb {1, 3, 4, 5, 6} ≤
      hb {1, 2, 3, 4, 5, 6} + hb {0, 1, 3, 4, 5, 6} := by
    have := hpm.submod {1, 2, 3, 4, 5, 6} {0, 1, 3, 4, 5, 6}
    rwa [show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ∪ {0, 1, 3, 4, 5, 6} =
        {0, 1, 2, 3, 4, 5, 6} by decide,
      show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ∩ {0, 1, 3, 4, 5, 6} =
        {1, 3, 4, 5, 6} by decide] at this
  have sm6 : hb {0, 1, 2, 4, 5, 6, 7} + hb {0, 1, 4, 5, 7} ≤
      hb {0, 1, 4, 5, 6, 7} + hb {0, 1, 2, 4, 5, 7} := by
    have := hpm.submod {0, 1, 4, 5, 6, 7} {0, 1, 2, 4, 5, 7}
    rwa [show ({0, 1, 4, 5, 6, 7} : Finset (Fin 8)) ∪ {0, 1, 2, 4, 5, 7} =
        {0, 1, 2, 4, 5, 6, 7} by decide,
      show ({0, 1, 4, 5, 6, 7} : Finset (Fin 8)) ∩ {0, 1, 2, 4, 5, 7} =
        {0, 1, 4, 5, 7} by decide] at this
  have sm7 : hb {0, 1, 2, 3, 4, 5, 6, 7} + hb {0, 1, 3, 4, 5, 7} ≤
      hb {0, 1, 3, 4, 5, 6, 7} + hb {0, 1, 2, 3, 4, 5, 7} := by
    have := hpm.submod {0, 1, 3, 4, 5, 6, 7} {0, 1, 2, 3, 4, 5, 7}
    rwa [show ({0, 1, 3, 4, 5, 6, 7} : Finset (Fin 8)) ∪ {0, 1, 2, 3, 4, 5, 7} =
        {0, 1, 2, 3, 4, 5, 6, 7} by decide,
      show ({0, 1, 3, 4, 5, 6, 7} : Finset (Fin 8)) ∩ {0, 1, 2, 3, 4, 5, 7} =
        {0, 1, 3, 4, 5, 7} by decide] at this
  have sm8 : hb {0, 2, 3, 4, 5, 6, 7} + hb {2, 3, 4, 5, 7} ≤
      hb {2, 3, 4, 5, 6, 7} + hb {0, 2, 3, 4, 5, 7} := by
    have := hpm.submod {2, 3, 4, 5, 6, 7} {0, 2, 3, 4, 5, 7}
    rwa [show ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) ∪ {0, 2, 3, 4, 5, 7} =
        {0, 2, 3, 4, 5, 6, 7} by decide,
      show ({2, 3, 4, 5, 6, 7} : Finset (Fin 8)) ∩ {0, 2, 3, 4, 5, 7} =
        {2, 3, 4, 5, 7} by decide] at this
  have sm9 : hb {0, 1, 2, 3, 4, 5, 6} + hb {1, 2, 3, 4, 5} ≤
      hb {1, 2, 3, 4, 5, 6} + hb {0, 1, 2, 3, 4, 5} := by
    have := hpm.submod {1, 2, 3, 4, 5, 6} {0, 1, 2, 3, 4, 5}
    rwa [show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ∪ {0, 1, 2, 3, 4, 5} =
        {0, 1, 2, 3, 4, 5, 6} by decide,
      show ({1, 2, 3, 4, 5, 6} : Finset (Fin 8)) ∩ {0, 1, 2, 3, 4, 5} =
        {1, 2, 3, 4, 5} by decide] at this
  have sm10 : hb {2, 3, 6} + hb {3} ≤ hb {3, 6} + hb {2, 3} := by
    have := hpm.submod {3, 6} {2, 3}
    rwa [show ({3, 6} : Finset (Fin 8)) ∪ {2, 3} = {2, 3, 6} by decide,
      show ({3, 6} : Finset (Fin 8)) ∩ {2, 3} = {3} by decide] at this
  have sm11 : hb {2, 3} + hb ∅ ≤ hb {2} + hb {3} := by
    have := hpm.submod {2} {3}
    rwa [show ({2} : Finset (Fin 8)) ∪ {3} = {2, 3} by decide,
      show ({2} : Finset (Fin 8)) ∩ {3} = ∅ by decide] at this
  have sm12 : hb {0, 1, 2, 3, 6, 7} + hb {1, 3, 6, 7} ≤ hb {1, 2, 3, 6, 7} + hb {0, 1, 3, 6, 7} := by
    have := hpm.submod {1, 2, 3, 6, 7} {0, 1, 3, 6, 7}
    rwa [show ({1, 2, 3, 6, 7} : Finset (Fin 8)) ∪ {0, 1, 3, 6, 7} = {0, 1, 2, 3, 6, 7} by decide,
      show ({1, 2, 3, 6, 7} : Finset (Fin 8)) ∩ {0, 1, 3, 6, 7} = {1, 3, 6, 7} by decide] at this
  have sm13 : hb {0, 1, 2, 3, 4, 5, 7} + hb {0, 1, 4, 5, 7} ≤
      hb {0, 1, 2, 4, 5, 7} + hb {0, 1, 3, 4, 5, 7} := by
    have := hpm.submod {0, 1, 2, 4, 5, 7} {0, 1, 3, 4, 5, 7}
    rwa [show ({0, 1, 2, 4, 5, 7} : Finset (Fin 8)) ∪ {0, 1, 3, 4, 5, 7} =
        {0, 1, 2, 3, 4, 5, 7} by decide,
      show ({0, 1, 2, 4, 5, 7} : Finset (Fin 8)) ∩ {0, 1, 3, 4, 5, 7} =
        {0, 1, 4, 5, 7} by decide] at this
  have sm14 : hb {0, 2, 3, 4, 5, 6} + hb {3, 4, 5, 6} ≤ hb {2, 3, 4, 5, 6} + hb {0, 3, 4, 5, 6} := by
    have := hpm.submod {2, 3, 4, 5, 6} {0, 3, 4, 5, 6}
    rwa [show ({2, 3, 4, 5, 6} : Finset (Fin 8)) ∪ {0, 3, 4, 5, 6} = {0, 2, 3, 4, 5, 6} by decide,
      show ({2, 3, 4, 5, 6} : Finset (Fin 8)) ∩ {0, 3, 4, 5, 6} = {3, 4, 5, 6} by decide] at this
  have sm15 : hb {0, 2, 3, 4, 6, 7} + hb {3, 4, 6, 7} ≤ hb {2, 3, 4, 6, 7} + hb {0, 3, 4, 6, 7} := by
    have := hpm.submod {2, 3, 4, 6, 7} {0, 3, 4, 6, 7}
    rwa [show ({2, 3, 4, 6, 7} : Finset (Fin 8)) ∪ {0, 3, 4, 6, 7} = {0, 2, 3, 4, 6, 7} by decide,
      show ({2, 3, 4, 6, 7} : Finset (Fin 8)) ∩ {0, 3, 4, 6, 7} = {3, 4, 6, 7} by decide] at this
  have sm16 : hb {2, 6} + hb ∅ ≤ hb {6} + hb {2} := by
    have := hpm.submod {6} {2}
    rwa [show ({6} : Finset (Fin 8)) ∪ {2} = {2, 6} by decide,
      show ({6} : Finset (Fin 8)) ∩ {2} = ∅ by decide] at this
  have sm17 : hb {0, 2, 3, 4, 5, 6} + hb {0, 4, 5, 6} ≤ hb {0, 2, 4, 5, 6} + hb {0, 3, 4, 5, 6} := by
    have := hpm.submod {0, 2, 4, 5, 6} {0, 3, 4, 5, 6}
    rwa [show ({0, 2, 4, 5, 6} : Finset (Fin 8)) ∪ {0, 3, 4, 5, 6} = {0, 2, 3, 4, 5, 6} by decide,
      show ({0, 2, 4, 5, 6} : Finset (Fin 8)) ∩ {0, 3, 4, 5, 6} = {0, 4, 5, 6} by decide] at this
  -- The 2 monotonicity inequalities + 2 share-ratio bounds + 1 Zhang–Yeung inequality:
  have mo1 : hb {0, 1, 2, 3, 4, 5, 7} ≤ hb {0, 1, 2, 3, 4, 5, 6, 7} := hpm.mono (by decide)
  have mo2 : hb {0, 1, 3, 4, 5, 6, 7} ≤ hb {0, 1, 2, 3, 4, 5, 6, 7} := hpm.mono (by decide)
  have hs6 : hb {6} ≤ σ := hbσ 6
  have hs2 : hb {2} ≤ σ := hbσ 2
  have hzy := zhangYeung_ineq_almostEntropic hbalm {6, 7} {0, 1} {2, 3} {4, 5}
  unfold zhangYeungExpr ingletonExpr condMutualInfo mutualInfo at hzy
  have hu1 : ({2, 3} : Finset (Fin 8)) ∪ {6, 7} = {2, 3, 6, 7} := by decide
  have hu2 : ({4, 5} : Finset (Fin 8)) ∪ {6, 7} = {4, 5, 6, 7} := by decide
  have hu3 : ({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {6, 7} = {2, 3, 4, 5, 6, 7} := by decide
  have hu4 : ({2, 3} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 2, 3} := by decide
  have hu5 : ({4, 5} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 4, 5} := by decide
  have hu6 : ({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {0, 1} = {0, 1, 2, 3, 4, 5} := by decide
  have hu7 : ({6, 7} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 6, 7} := by decide
  have hu8 : ({2, 3} : Finset (Fin 8)) ∪ {4, 5} = {2, 3, 4, 5} := by decide
  have hu9 : ({6, 7} : Finset (Fin 8)) ∪ {4, 5} = {4, 5, 6, 7} := by decide
  have hu10 : ({6, 7} : Finset (Fin 8)) ∪ {2, 3} ∪ {4, 5} = {2, 3, 4, 5, 6, 7} := by decide
  have hu11 : ({6, 7} : Finset (Fin 8)) ∪ {2, 3} = {2, 3, 6, 7} := by decide
  have hu12 : ({4, 5} : Finset (Fin 8)) ∪ {2, 3} = {2, 3, 4, 5} := by decide
  have hu13 : ({6, 7} : Finset (Fin 8)) ∪ {4, 5} ∪ {2, 3} = {2, 3, 4, 5, 6, 7} := by decide
  rw [hu3, hu6, hu10, hu13, hu1, hu2, hu4, hu5, hu7, hu8, hu9, hu11, hu12] at hzy
  -- Rewrite every secret-containing term, then every non-canonical orbit term:
  simp only [u67, u0167, u1367, a2367, u3467, a4567, a01367, u01457, a03467, a12367, u23457,
    a23467, a012367, a012457, a013457, a014567, a023457, a023467, a234567, a0123457, a0124567,
    a0134567, a0234567, aAll,
    h0] at hzy mo1 mo2 sm1 sm2 sm3 sm4 sm5 sm6 sm7 sm8 sm9 sm10 sm11 sm12 sm13 sm14 sm15 sm16 sm17
  simp only [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19,
    o20, o21, o22, o23, o24, o25,
    o26] at hzy mo1 mo2 sm1 sm2 sm3 sm4 sm5 sm6 sm7 sm8 sm9 sm10 sm11 sm12 sm13 sm14 sm15 sm16 sm17
  linarith

/-- **Sharp `9 / 8` Bound on Vámos Port `V_1` (`vamosV1_nonshannon_bounds`):**
For EVERY almost-entropic secret-sharing realization `h ∈ AlmostEntropicCone 8` of the end
Vámos port `vamosV1Access`, `9 / 8 ≤ shareRatio` (`infoRate ≤ 8 / 9`), immediately implying both:
- (`Metcalf–Burton '11`, `doi:10.1016/j.disc.2011.01.003`) `21 / 19 ≤ shareRatio`
  (`infoRate ≤ 19 / 21`), and
- (`BLP '08`, `doi:10.1007/978-3-540-78524-8_12`) `11 / 10 ≤ shareRatio`
  (`infoRate ≤ 10 / 11`). -/
theorem vamosV1_nonshannon_bounds {h : EntropyVec 8} (halm : h ∈ AlmostEntropicCone 8)
    (hss : IsSecretSharingPolymatroid vamosV1Access h) :
    ((9 : ℝ) / 8 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 8 / 9) ∧
    ((21 : ℝ) / 19 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 19 / 21) ∧
    ((11 : ℝ) / 10 ≤ shareRatio (by omega) h ∧ infoRate (by omega) h ≤ 10 / 11) := by
  have hnorm := normalize_secretSharing (by omega : 0 < 7) hss
  rcases hnorm with ⟨hss', h1, _, _, hle, halm_fn⟩
  have h98 := v1_averaged_9_8 (halm_fn halm) hss' h1 hle
  have hsr98 : (9 : ℝ) / 8 ≤ shareRatio (by omega) h := by linarith
  have hmax_pos : 0 < maxShare (by omega) h := by
    have : 0 < shareRatio (by omega) h := by linarith
    unfold shareRatio at this
    exact (div_pos_iff_of_pos_right hss.secret_pos).mp this
  have hir89 : infoRate (by omega) h ≤ 8 / 9 := by
    have hinv : (8 : ℝ) / 9 = ((9 : ℝ) / 8)⁻¹ := by norm_num
    rw [hinv]
    exact (infoRate_le_iff_le_shareRatio (by omega) h hss.secret_pos hmax_pos
      (by norm_num)).mpr hsr98
  exact ⟨⟨hsr98, hir89⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Seymour (`'92`) Non-Ideality of the Vámos Matroid Ports (`seymour_vamos_ports_not_ideal`):**
Neither the middle port `V_6` nor the end port `V_1` of `vamosMatroid` admits an ideal
(`shareRatio = 1`, `infoRate = 1`) almost-entropic secret-sharing realization
(`Seymour '92`, `doi:10.1016/0095-8956(92)90007-K`). -/
theorem seymour_vamos_ports_not_ideal :
    (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSS (by omega) vamosV6Access h) ∧
    (∀ h ∈ AlmostEntropicCone 8, ¬ IsIdealSS (by omega) vamosV1Access h) := by
  refine ⟨fun h halm ⟨hss, hsr⟩ => ?_, fun h halm ⟨hss, hsr⟩ => ?_⟩
  · have h1 := (vamosV6_nonshannon_bounds halm hss).1.1; linarith
  · have h1 := (vamosV1_nonshannon_bounds halm hss).1.1; linarith

end VamosSecretSharingPorts

/-! ## Section 5: Beimel–Orlov (`'11`) `O(n)` Ceiling & Choice-Free Witness #4 -/

section BeimelOrlovLinearCeiling

/-- Purely computable bitmask evaluation of a `pairBit` polymatroid on `(m₁, m₂)` at subset mask `S`. -/
def boPairBitNat (m₁ m₂ S : Nat) : Nat :=
  if (S &&& m₁) != 0 || (S &&& m₂) != 0 then 1 else 0

/-- Purely computable `4`-variable Ingleton `Box` integer value for a pair-bit on masks `(m₁, m₂)`. -/
def boPairBoxInt (m₁ m₂ : Nat) : Int :=
  let h := fun S => (boPairBitNat m₁ m₂ S : Int)
  h 5 + h 9 + h 6 + h 10 + h 12 - (h 13 + h 14 + h 3 + h 4 + h 8)

/-- Purely computable `5`-variable `Kinser_5` integer value for a pair-bit on masks `(m₁, m₂)`. -/
def boPairK5Int (m₁ m₂ : Nat) : Int :=
  let h := fun S => (boPairBitNat m₁ m₂ S : Int)
  h 7 + h 9 + h 14 + h 18 + h 21 - (h 1 + h 2 + h 28 + h 15 + h 23)

private def boBoxSets : List Nat := [4, 8, 3, 5, 9, 6, 10, 12, 13, 14]

private def boK5Sets : List Nat := [1, 2, 28, 15, 23, 7, 9, 14, 18, 21]

private def boBoxTuples : List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
  [((8, 7), (9, 7), (8, 7), (9, 7)),
   ((2, 3), (2, 5), (2, 3), (2, 5)),
   ((2, 4), (2, 6), (2, 4), (2, 6)),
   ((8, 3), (8, 4), (8, 7), (8, 7)),
   ((9, 5), (9, 6), (9, 7), (9, 7)),
   ((7, 3), (7, 4), (7, 5), (7, 6))]

private def boK5Tuples : List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) :=
  [((3, 5), (4, 5), (3, 5), (4, 5)),
   ((2, 6), (2, 9), (2, 6), (2, 9)),
   ((2, 7), (2, 8), (2, 7), (2, 8)),
   ((3, 5), (3, 6), (3, 7), (3, 7)),
   ((4, 5), (4, 8), (4, 9), (4, 9)),
   ((3, 6), (3, 7), (3, 8), (3, 9))]

private def boBit (bits idx : Nat) : Bool := (bits / 2 ^ idx) % 2 == 1

private def boGetSet (sets : List Nat) (idx : Nat) : Nat := sets.getD idx 0

private def boTupleHolds (sets : List Nat) (bits ms : Nat)
    (t : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) : Bool :=
  let okPair (p : Nat × Nat) : Bool :=
    boBit bits p.1 && ((boGetSet sets p.1 &&& ms) == 0) && !boBit bits p.2
  okPair t.1 && okPair t.2.1 && okPair t.2.2.1 && okPair t.2.2.2

private def boTupleForcesPos (sets : List Nat) (N : Nat) (posFn : Nat → Nat → Bool)
    (t : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) : Bool :=
  let cands (p : Nat × Nat) : List Nat :=
    (List.range N).filter fun m =>
      (boGetSet sets p.1 &&& m) != 0 && (boGetSet sets p.2 &&& m) == 0
  let c1 := cands t.1
  let c2 := cands t.2.1
  let c3 := cands t.2.2.1
  let c4 := cands t.2.2.2
  c1.all fun m1 => c2.all fun m2 =>
    if posFn m1 m2 then true
    else c3.all fun m3 =>
      if posFn m1 m3 || posFn m2 m3 then true
      else c4.all fun m4 => posFn m1 m4 || posFn m2 m4 || posFn m3 m4

private def boMonoCheck (sets : List Nat) (bits : Nat) : Bool :=
  (List.range 10).all fun i => (List.range 10).all fun j =>
    let si := boGetSet sets i
    let sj := boGetSet sets j
    !((si &&& sj) == si && boBit bits i && !boBit bits j)

private def boMsConsistent (sets : List Nat) (bits ms : Nat) : Bool :=
  (List.range 10).all fun i => !((boGetSet sets i &&& ms) != 0 && !boBit bits i)

private def boBoxNeg (bits : Nat) : Bool :=
  let b (i : Nat) : Int := if boBit bits i then 1 else 0
  decide (b 3 + b 4 + b 5 + b 6 + b 7 - (b 8 + b 9 + b 2 + b 0 + b 1) < 0)

private def boK5Neg (bits : Nat) : Bool :=
  let b (i : Nat) : Int := if boBit bits i then 1 else 0
  decide (b 5 + b 6 + b 7 + b 8 + b 9 - (b 0 + b 1 + b 2 + b 3 + b 4) < 0)

private def boBoxCoverCheck : Bool :=
  (List.range 32).all fun hi => (List.range 32).all fun lo =>
    let bits := hi * 32 + lo
    if boMonoCheck boBoxSets bits && boBoxNeg bits then
      (List.range 16).all fun ms =>
        if boMsConsistent boBoxSets bits ms then
          boBoxTuples.any fun t => boTupleHolds boBoxSets bits ms t
        else true
    else true

private def boK5CoverCheck : Bool :=
  (List.range 32).all fun hi => (List.range 32).all fun lo =>
    let bits := hi * 32 + lo
    if boMonoCheck boK5Sets bits && boK5Neg bits then
      (List.range 32).all fun ms =>
        if boMsConsistent boK5Sets bits ms then
          boK5Tuples.any fun t => boTupleHolds boK5Sets bits ms t
        else true
    else true

private def boBoxTuplesPos : Bool :=
  boBoxTuples.all (boTupleForcesPos boBoxSets 16 fun a b => decide (0 < boPairBoxInt a b))

private def boK5TuplesPos : Bool :=
  boK5Tuples.all (boTupleForcesPos boK5Sets 32 fun a b => decide (0 < boPairK5Int a b))

/-- **Choice-Free `decide` Witness #4 (`beimel_orlov_clique_witness_decide`):**
Purely computable kernel verification certifying that:
1. The `6` explicit four-tuples `boBoxTuples` cover **every** monotone, secret-consistent `0/1`
   pattern violating `Box ≥ 0` across all `1,024 × 16` configurations, and every candidate
   quadruple `(m₁, m₂, m₃, m₄)` contains a pair `(m_p, m_q)` with `boPairBoxInt m_p m_q ≥ 1`;
2. The `6` explicit four-tuples `boK5Tuples` cover **every** monotone, secret-consistent `0/1`
   pattern violating `Kinser_5 ≥ 0` across all `1,024 × 32` configurations, and every candidate
   quadruple `(m₁, m₂, m₃, m₄)` contains a pair `(m_p, m_q)` with `boPairK5Int m_p m_q ≥ 1`. -/
theorem beimel_orlov_clique_witness_decide :
    boBoxCoverCheck = true ∧ boBoxTuplesPos = true ∧
    boK5CoverCheck = true ∧ boK5TuplesPos = true := by
  decide

/-- Set of ordered participant pairs `(i, j) ∈ Fin n × Fin n` with `i ≤ j` (including diagonal). -/
def pairsLE (n : Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2

/-- Diagonal-inclusive pair-sum polymatroid `f_W^{≤}(S) := ∑_{i ≤ j} 1[i ∈ S ∨ j ∈ S]` in
`SubspaceRankCone (n + 1)`. -/
def pairSumVecLE (n : Nat) : EntropyVec (n + 1) :=
  fun S => ∑ p ∈ pairsLE n, pairBit p.1 p.2 S

private lemma pairSumVecLE_eq_add_diag (n : Nat) (S : Finset (Fin (n + 1))) :
    pairSumVecLE n S = pairSumVec n S + ∑ i : Fin n, pairBit i i S := by
  unfold pairSumVecLE pairSumVec
  let diag : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n => (i, i)
  have hpart : pairsLE n = pairsLT n ∪ diag := by
    ext ⟨i, j⟩
    simp only [pairsLE, pairsLT, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr ⟨i, rfl, rfl⟩
    · rintro (hlt | ⟨k, rfl, rfl⟩)
      · exact le_of_lt hlt
      · exact le_rfl
  have hdisj : Disjoint (pairsLT n) diag := by
    rw [Finset.disjoint_left]; intro ⟨i, j⟩ hlt hd
    simp only [pairsLT, Finset.mem_filter, Finset.mem_univ, true_and] at hlt
    simp only [diag, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at hd
    rcases hd with ⟨k, rfl, rfl⟩; exact lt_irrefl _ hlt
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]

/-- Diagonal-inclusive Beimel–Orlov polymatroid `boVecLE c Γ S := c * pairSumVecLE n S + δ_Γ(S)`
achieving share ratio at most `c * n + 1 ≤ (c + 1) * n` for all `n ≥ 1`. -/
noncomputable def boVecLE {n : Nat} (c : ℝ) (Γ : AccessStructure n) : EntropyVec (n + 1) :=
  fun S => c * pairSumVecLE n S + deltaAccessVec Γ S

private lemma diagSum_isPolymatroid (n : Nat) :
    IsPolymatroid (fun S : Finset (Fin (n + 1)) => ∑ i : Fin n, pairBit i i S) := by
  have hgen : ∀ (P : Finset (Fin n)),
      SubspaceRankCone (n + 1) (fun S => ∑ i ∈ P, pairBit i i S) := by
    intro P; induction P using Finset.induction_on with
    | empty =>
        have h0 : (fun S : Finset (Fin (n + 1)) => ∑ i ∈ (∅ : Finset (Fin n)), pairBit i i S) = 0 := by
          funext S; simp
        rw [h0]; exact SubspaceRankCone.zero
    | @insert a s ha ih =>
        have hadd : (fun S : Finset (Fin (n + 1)) => ∑ i ∈ insert a s, pairBit i i S) =
            fun S => pairBit a a S + ∑ i ∈ s, pairBit i i S := by
          funext S; exact Finset.sum_insert ha
        rw [hadd]; exact SubspaceRankCone.add (pairBit_mem_subspaceRankCone a a) ih
  exact almostEntropic_subset_polymatroid (n + 1)
    (subspaceRankCone_subset_almostEntropic (hgen Finset.univ))

private lemma boVecLE_isSecretSharingPolymatroid {n : Nat} {c : ℝ} (hc : 1 ≤ c)
    (Γ : AccessStructure n) : IsSecretSharingPolymatroid Γ (boVecLE c Γ) := by
  have hss0 := boVec_isSecretSharingPolymatroid hc Γ
  have hdp := diagSum_isPolymatroid n
  have hsplit : ∀ S, boVecLE c Γ S = boVec c Γ S + c * ∑ i : Fin n, pairBit i i S := fun S => by
    unfold boVecLE boVec; rw [pairSumVecLE_eq_add_diag]; ring
  have hdiag_sec : (∑ i : Fin n, pairBit i i {secretIdx n}) = 0 :=
    Finset.sum_eq_zero fun i _ => by unfold pairBit; simp [castSucc_ne_secretIdx]
  have hdiag_ins : ∀ S : Finset (Fin (n + 1)),
      (∑ i : Fin n, pairBit i i (S ∪ {secretIdx n})) = ∑ i : Fin n, pairBit i i S := fun S =>
    Finset.sum_congr rfl fun i _ => by unfold pairBit; simp [castSucc_ne_secretIdx]
  exact
    { isPolymatroid :=
        { empty_eq := by rw [hsplit, hss0.isPolymatroid.empty_eq, hdp.empty_eq]; ring
          mono := fun hST => by
            rw [hsplit, hsplit]
            have h1 := hss0.isPolymatroid.mono hST
            have h2 := mul_le_mul_of_nonneg_left (hdp.mono hST) (by linarith : 0 ≤ c)
            linarith
          submod := fun S T => by
            simp_rw [hsplit]
            have h1 := hss0.isPolymatroid.submod S T
            have h2 := mul_le_mul_of_nonneg_left (hdp.submod S T) (by linarith : 0 ≤ c)
            linarith }
      secret_pos := by rw [hsplit, hdiag_sec, mul_zero, add_zero]; exact hss0.secret_pos
      reconstruct := fun X hX => by
        rw [hsplit, hsplit, hdiag_ins, hss0.reconstruct X hX]
      secrecy := fun X hX => by
        rw [hsplit, hsplit, hsplit, hdiag_ins, hdiag_sec, mul_zero, add_zero, hss0.secrecy X hX]
        ring }

private lemma boVecLE_shareRatio_le {n : Nat} (hn : 0 < n) {c : ℝ} (hc : 1 ≤ c)
    (Γ : AccessStructure n) :
    shareRatio hn (boVecLE c Γ) ≤ (c + 1) * (n : ℝ) ∧
    (1 : ℝ) / ((c + 1) * (n : ℝ)) ≤ infoRate hn (boVecLE c Γ) := by
  have hs1 : boVecLE c Γ {secretIdx n} = 1 := by
    unfold boVecLE
    rw [pairSumVecLE_eq_add_diag, pairSumVec_secret]
    have hd : (∑ i : Fin n, pairBit i i {secretIdx n}) = 0 :=
      Finset.sum_eq_zero fun i _ => by unfold pairBit; simp [castSucc_ne_secretIdx]
    rw [hd, add_zero, mul_zero, zero_add]
    unfold deltaAccessVec; simp
  have hdiag_sing : ∀ i : Fin n, (∑ j : Fin n, pairBit j j {i.castSucc}) = 1 := fun i => by
    rw [Finset.sum_eq_single i]
    · unfold pairBit; simp
    · intro j _ hji; unfold pairBit; simp [Fin.castSucc_inj, hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hmax : maxShare hn (boVecLE c Γ) ≤ (c + 1) * (n : ℝ) := by
    rw [maxShare_le_iff]; intro i
    unfold boVecLE; rw [pairSumVecLE_eq_add_diag, pairSumVec_singleton hn i, hdiag_sing i]
    have hd := (deltaAccessVec_bounds Γ {i.castSucc}).2
    have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hcast]; nlinarith
  have hsr : shareRatio hn (boVecLE c Γ) ≤ (c + 1) * (n : ℝ) := by
    unfold shareRatio; rw [hs1, div_one]; exact hmax
  have hsr_pos : 0 < shareRatio hn (boVecLE c Γ) := by
    unfold shareRatio; rw [hs1, div_one]
    have hi : c * pairSumVecLE n {(⟨0, hn⟩ : Fin n).castSucc} +
        deltaAccessVec Γ {(⟨0, hn⟩ : Fin n).castSucc} ≤ maxShare hn (boVecLE c Γ) :=
      single_le_maxShare hn (boVecLE c Γ) ⟨0, hn⟩
    rw [pairSumVecLE_eq_add_diag, pairSumVec_singleton hn ⟨0, hn⟩, hdiag_sing ⟨0, hn⟩] at hi
    have hd := (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1
    have hcast : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hcast] at hi; nlinarith
  have hcn_pos : 0 < (c + 1) * (n : ℝ) := mul_pos (by linarith) (by exact_mod_cast hn)
  have hir : (1 : ℝ) / ((c + 1) * (n : ℝ)) ≤ infoRate hn (boVecLE c Γ) := by
    rw [infoRate_eq_inv_shareRatio, one_div]
    exact (inv_le_inv₀ hcn_pos hsr_pos).mpr hsr
  exact ⟨hsr, hir⟩

private lemma boBit_range10_eq (f : Nat → Bool) (idx : Nat) (hidx : idx < 10) :
    boBit (∑ j ∈ Finset.range 10, if f j then 2 ^ j else 0) idx = f idx := by
  unfold boBit
  have hsum_val : ∀ (k : Nat), ∀ i < k,
      ((∑ j ∈ Finset.range k, if f j then 2 ^ j else 0) / 2 ^ i) % 2 =
        if f i then 1 else 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ r ih =>
        intro i hi
        rw [Finset.sum_range_succ]
        by_cases hir : i = r
        · subst hir
          have hlt : ∑ j ∈ Finset.range i, (if f j then 2 ^ j else 0) < 2 ^ i := by
            clear ih hi; induction i with
            | zero => simp
            | succ t iht => rw [Finset.sum_range_succ, pow_succ]; split_ifs <;> omega
          cases hfi : f i
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [Nat.div_eq_of_lt hlt]
          · simp only [↓reduceIte]
            rw [Nat.add_div_right _ (pow_pos (by norm_num) i), Nat.div_eq_of_lt hlt]
        · have hir' : i < r := by omega
          have hterm_div : (if f r then 2 ^ r else 0) =
              2 ^ i * (2 * (if f r then 2 ^ (r - i - 1) else 0)) := by
            split_ifs
            · rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
            · simp
          rw [hterm_div, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) i),
            Nat.add_mul_mod_self_left]
          exact ih i hir'
  rw [hsum_val 10 idx hidx]
  cases f idx <;> rfl

private lemma boSum_range10_lt (f : Nat → Bool) :
    (∑ j ∈ Finset.range 10, if f j then 2 ^ j else 0) < 1024 := by
  have hlt : ∀ k : Nat, ∑ j ∈ Finset.range k, (if f j then 2 ^ j else 0) < 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, pow_succ]; split_ifs <;> omega
  exact hlt 10

private lemma mask5_test_decide : ∀ (pA pB pC pD pE bA bB bC bD bE : Bool),
    (((if pA then 1 else 0) + (if pB then 2 else 0) + (if pC then 4 else 0) +
      (if pD then 8 else 0) + (if pE then 16 else 0)) &&&
     ((if bA then 1 else 0) + (if bB then 2 else 0) + (if bC then 4 else 0) +
      (if bD then 8 else 0) + (if bE then 16 else 0)) ≠ 0) ↔
    ((pA && bA) || (pB && bB) || (pC && bC) || (pD && bD) || (pE && bE)) = true := by
  decide

private lemma pairBit_ingleton_eq_int {n : Nat} (i j : Fin n) (A B C D : Finset (Fin (n + 1))) :
    let m (x : Fin (n + 1)) : Nat :=
      (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) +
      (if x ∈ C then 4 else 0) + (if x ∈ D then 8 else 0)
    ingletonExpr (pairBit i j) C D A B = (boPairBoxInt (m i.castSucc) (m j.castSucc) : ℝ) := by
  intro m
  have hbit : ∀ (S : Finset (Fin (n + 1))) (mask : Nat),
      (∀ x : Fin (n + 1), x ∈ S ↔ (mask &&& m x) ≠ 0) →
      pairBit i j S = (boPairBitNat (m i.castSucc) (m j.castSucc) mask : ℝ) := fun S mask hS => by
    unfold pairBit boPairBitNat
    have hi := hS i.castSucc; have hj := hS j.castSucc
    by_cases h1 : (mask &&& m i.castSucc) = 0 <;> by_cases h2 : (mask &&& m j.castSucc) = 0 <;>
      simp [h1, h2, hi, hj]
  have hcheck : ∀ (S : Finset (Fin (n + 1))) (mask : Nat) (pA pB pC pD : Bool),
      (mask = (if pA then 1 else 0) + (if pB then 2 else 0) +
        (if pC then 4 else 0) + (if pD then 8 else 0)) →
      (∀ x : Fin (n + 1), x ∈ S ↔
        (pA = true ∧ x ∈ A) ∨ (pB = true ∧ x ∈ B) ∨ (pC = true ∧ x ∈ C) ∨ (pD = true ∧ x ∈ D)) →
      ∀ x : Fin (n + 1), x ∈ S ↔ (mask &&& m x) ≠ 0 := by
    intro S mask pA pB pC pD hm hS x
    rw [hS x, hm]
    let bA := decide (x ∈ A); let bB := decide (x ∈ B)
    let bC := decide (x ∈ C); let bD := decide (x ∈ D)
    have hmx : m x = (if bA then 1 else 0) + (if bB then 2 else 0) +
        (if bC then 4 else 0) + (if bD then 8 else 0) + (if false then 16 else 0) := by
      unfold m bA bB bC bD; simp
    have hmask : (if pA then 1 else 0) + (if pB then 2 else 0) +
        (if pC then 4 else 0) + (if pD then 8 else 0) =
        (if pA then 1 else 0) + (if pB then 2 else 0) +
        (if pC then 4 else 0) + (if pD then 8 else 0) + (if false then 16 else 0) := by simp
    rw [hmx, hmask, mask5_test_decide pA pB pC pD false bA bB bC bD false]
    simp [bA, bB, bC, bD, or_assoc]
  have h5 := hbit (C ∪ A) 5 (hcheck _ 5 true false true false rfl (by intro x; simp [or_comm]))
  have h9 := hbit (D ∪ A) 9 (hcheck _ 9 true false false true rfl (by intro x; simp [or_comm]))
  have h6 := hbit (C ∪ B) 6 (hcheck _ 6 false true true false rfl (by intro x; simp [or_comm]))
  have h10 := hbit (D ∪ B) 10 (hcheck _ 10 false true false true rfl (by intro x; simp [or_comm]))
  have h12 := hbit (C ∪ D) 12 (hcheck _ 12 false false true true rfl (by intro x; simp))
  have h13 := hbit (C ∪ D ∪ A) 13 (hcheck _ 13 true false true true rfl
    (by intro x; simp [Finset.mem_union]; tauto))
  have h14 := hbit (C ∪ D ∪ B) 14 (hcheck _ 14 false true true true rfl
    (by intro x; simp [Finset.mem_union]; tauto))
  have h3 := hbit (A ∪ B) 3 (hcheck _ 3 true true false false rfl (by intro x; simp))
  have h4 := hbit C 4 (hcheck _ 4 false false true false rfl (by intro x; simp))
  have h8 := hbit D 8 (hcheck _ 8 false false false true rfl (by intro x; simp))
  unfold ingletonExpr condMutualInfo mutualInfo boPairBoxInt
  rw [h5, h9, h6, h10, h12, h13, h14, h3, h4, h8]
  push_cast; ring

private lemma pairBit_kinser5_eq_int {n : Nat} (i j : Fin n)
    (A B C D E : Finset (Fin (n + 1))) :
    let m (x : Fin (n + 1)) : Nat :=
      (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) +
      (if x ∈ C then 4 else 0) + (if x ∈ D then 8 else 0) + (if x ∈ E then 16 else 0)
    kinser5Expr (pairBit i j) A B C D E = (boPairK5Int (m i.castSucc) (m j.castSucc) : ℝ) := by
  intro m
  have hbit : ∀ (S : Finset (Fin (n + 1))) (mask : Nat),
      (∀ x : Fin (n + 1), x ∈ S ↔ (mask &&& m x) ≠ 0) →
      pairBit i j S = (boPairBitNat (m i.castSucc) (m j.castSucc) mask : ℝ) := fun S mask hS => by
    unfold pairBit boPairBitNat
    have hi := hS i.castSucc; have hj := hS j.castSucc
    by_cases h1 : (mask &&& m i.castSucc) = 0 <;> by_cases h2 : (mask &&& m j.castSucc) = 0 <;>
      simp [h1, h2, hi, hj]
  have hcheck : ∀ (S : Finset (Fin (n + 1))) (mask : Nat) (pA pB pC pD pE : Bool),
      (mask = (if pA then 1 else 0) + (if pB then 2 else 0) +
        (if pC then 4 else 0) + (if pD then 8 else 0) + (if pE then 16 else 0)) →
      (∀ x : Fin (n + 1), x ∈ S ↔
        (pA = true ∧ x ∈ A) ∨ (pB = true ∧ x ∈ B) ∨ (pC = true ∧ x ∈ C) ∨
        (pD = true ∧ x ∈ D) ∨ (pE = true ∧ x ∈ E)) →
      ∀ x : Fin (n + 1), x ∈ S ↔ (mask &&& m x) ≠ 0 := by
    intro S mask pA pB pC pD pE hm hS x
    rw [hS x, hm]
    let bA := decide (x ∈ A); let bB := decide (x ∈ B); let bC := decide (x ∈ C)
    let bD := decide (x ∈ D); let bE := decide (x ∈ E)
    have hmx : m x = (if bA then 1 else 0) + (if bB then 2 else 0) +
        (if bC then 4 else 0) + (if bD then 8 else 0) + (if bE then 16 else 0) := by
      unfold m bA bB bC bD bE; simp
    rw [hmx, mask5_test_decide pA pB pC pD pE bA bB bC bD bE]
    simp [bA, bB, bC, bD, bE, or_assoc]
  have h7 := hbit (A ∪ B ∪ C) 7 (hcheck _ 7 true true true false false rfl
    (by intro x; simp [Finset.mem_union]))
  have h9 := hbit (A ∪ D) 9 (hcheck _ 9 true false false true false rfl (by intro x; simp))
  have h14 := hbit (B ∪ C ∪ D) 14 (hcheck _ 14 false true true true false rfl
    (by intro x; simp [Finset.mem_union]))
  have h18 := hbit (B ∪ E) 18 (hcheck _ 18 false true false false true rfl (by intro x; simp))
  have h21 := hbit (A ∪ C ∪ E) 21 (hcheck _ 21 true false true false true rfl
    (by intro x; simp [Finset.mem_union]))
  have h1 := hbit A 1 (hcheck _ 1 true false false false false rfl (by intro x; simp))
  have h2 := hbit B 2 (hcheck _ 2 false true false false false rfl (by intro x; simp))
  have h28 := hbit (C ∪ D ∪ E) 28 (hcheck _ 28 false false true true true rfl
    (by intro x; simp [Finset.mem_union]))
  have h15 := hbit (A ∪ B ∪ C ∪ D) 15 (hcheck _ 15 true true true true false rfl
    (by intro x; simp [Finset.mem_union]))
  have h23 := hbit (A ∪ B ∪ C ∪ E) 23 (hcheck _ 23 true true true false true rfl
    (by intro x; simp [Finset.mem_union]))
  unfold kinser5Expr boPairK5Int
  rw [h7, h9, h14, h18, h21, h1, h2, h28, h15, h23]
  push_cast; ring

private lemma mask5_bit_iff {n : Nat} (A B C D E : Finset (Fin (n + 1))) (x : Fin (n + 1))
    (pA pB pC pD pE : Bool) :
    (((pA = true ∧ x ∈ A) ∨ (pB = true ∧ x ∈ B) ∨ (pC = true ∧ x ∈ C) ∨
      (pD = true ∧ x ∈ D) ∨ (pE = true ∧ x ∈ E)) ↔
      ((((if pA then 1 else 0) + (if pB then 2 else 0) + (if pC then 4 else 0) +
         (if pD then 8 else 0) + (if pE then 16 else 0)) &&&
        ((if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) + (if x ∈ C then 4 else 0) +
         (if x ∈ D then 8 else 0) + (if x ∈ E then 16 else 0))) ≠ 0)) := by
  let bA := decide (x ∈ A); let bB := decide (x ∈ B); let bC := decide (x ∈ C)
  let bD := decide (x ∈ D); let bE := decide (x ∈ E)
  have hmx : (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) + (if x ∈ C then 4 else 0) +
      (if x ∈ D then 8 else 0) + (if x ∈ E then 16 else 0) =
      (if bA then 1 else 0) + (if bB then 2 else 0) + (if bC then 4 else 0) +
      (if bD then 8 else 0) + (if bE then 16 else 0) := by
    unfold bA bB bC bD bE; simp
  rw [hmx, mask5_test_decide pA pB pC pD pE bA bB bC bD bE]
  simp [bA, bB, bC, bD, bE, or_assoc]

private lemma box_Svec_mask {n : Nat} (A B C D : Finset (Fin (n + 1))) (idx : Nat) (hidx : idx < 10)
    (x : Fin (n + 1)) :
    let Svec : Nat → Finset (Fin (n + 1)) := fun i =>
      match i with
      | 0 => C | 1 => D | 2 => A ∪ B | 3 => C ∪ A | 4 => D ∪ A
      | 5 => C ∪ B | 6 => D ∪ B | 7 => C ∪ D | 8 => C ∪ D ∪ A | _ => C ∪ D ∪ B
    let mx : Nat :=
      (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) +
      (if x ∈ C then 4 else 0) + (if x ∈ D then 8 else 0)
    x ∈ Svec idx ↔ (boGetSet boBoxSets idx &&& mx) ≠ 0 := by
  intro Svec mx
  have h4 : ∀ pA pB pC pD : Bool,
      ((pA = true ∧ x ∈ A) ∨ (pB = true ∧ x ∈ B) ∨ (pC = true ∧ x ∈ C) ∨ (pD = true ∧ x ∈ D)) ↔
      ((((if pA then 1 else 0) + (if pB then 2 else 0) +
         (if pC then 4 else 0) + (if pD then 8 else 0)) &&& mx) ≠ 0) := fun pA pB pC pD => by
    have h := mask5_bit_iff A B C D ∅ x pA pB pC pD false
    simpa [mx] using h
  have hcase : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
      idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [Svec, boGetSet, boBoxSets] using h4 false false true false
  · simpa [Svec, boGetSet, boBoxSets] using h4 false false false true
  · simpa [Svec, boGetSet, boBoxSets] using h4 true true false false
  · simpa [Svec, boGetSet, boBoxSets, or_comm] using h4 true false true false
  · simpa [Svec, boGetSet, boBoxSets, or_comm] using h4 true false false true
  · simpa [Svec, boGetSet, boBoxSets, or_comm] using h4 false true true false
  · simpa [Svec, boGetSet, boBoxSets, or_comm] using h4 false true false true
  · simpa [Svec, boGetSet, boBoxSets] using h4 false false true true
  · exact (show x ∈ Svec 8 ↔ (x ∈ A ∨ x ∈ C ∨ x ∈ D) by simp [Svec]; tauto).trans
      (by simpa [boGetSet, boBoxSets] using h4 true false true true)
  · exact (show x ∈ Svec 9 ↔ (x ∈ B ∨ x ∈ C ∨ x ∈ D) by simp [Svec]; tauto).trans
      (by simpa [boGetSet, boBoxSets] using h4 false true true true)

/-- For EVERY `n`, EVERY `AccessStructure n`, and EVERY `4` subsets `A, B, C, D ⊆ Fin (n + 1)`,
`boVecLE 3 Γ` satisfies Ingleton's inequality `0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B`. -/
theorem boVec3_ingleton_nonneg {n : Nat} (Γ : AccessStructure n)
    (A B C D : Finset (Fin (n + 1))) :
    0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B := by
  classical
  have hsplit : ingletonExpr (boVecLE 3 Γ) C D A B =
      3 * ingletonExpr (pairSumVecLE n) C D A B + ingletonExpr (deltaAccessVec Γ) C D A B := by
    unfold boVecLE ingletonExpr condMutualInfo mutualInfo; ring
  have hsumW : ingletonExpr (pairSumVecLE n) C D A B =
      ∑ p ∈ pairsLE n, ingletonExpr (pairBit p.1 p.2) C D A B := by
    unfold pairSumVecLE ingletonExpr condMutualInfo mutualInfo
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm_nn : ∀ p ∈ pairsLE n, 0 ≤ ingletonExpr (pairBit p.1 p.2) C D A B := fun p _ =>
    ingleton_ineq_subspaceRankCone (pairBit_mem_subspaceRankCone p.1 p.2) A B C D
  have hd_lb : -3 ≤ ingletonExpr (deltaAccessVec Γ) C D A B := by
    unfold ingletonExpr condMutualInfo mutualInfo
    have hc1 := deltaAccessVec_mono Γ (Finset.subset_union_left (s₁ := C) (s₂ := D))
    have hc2 := deltaAccessVec_mono Γ (Finset.subset_union_left (s₁ := D) (s₂ := A))
    have b1 := deltaAccessVec_bounds Γ (C ∪ A)
    have b2 := deltaAccessVec_bounds Γ (C ∪ B)
    have b3 := deltaAccessVec_bounds Γ (D ∪ B)
    have b4 := deltaAccessVec_bounds Γ (C ∪ D ∪ A)
    have b5 := deltaAccessVec_bounds Γ (C ∪ D ∪ B)
    have b6 := deltaAccessVec_bounds Γ (A ∪ B)
    linarith
  by_contra hneg; push Not at hneg
  -- No pair `(i, j)` with `i ≤ j` can have `ingletonExpr (pairBit i j) ≥ 1`, else `3 * 1 - 3 = 0`!
  let m (x : Fin (n + 1)) : Nat :=
    (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) +
    (if x ∈ C then 4 else 0) + (if x ∈ D then 8 else 0)
  have hm_lt : ∀ x : Fin (n + 1), m x < 16 := fun x => by unfold m; split_ifs <;> omega
  have hall_zero : ∀ i j : Fin n, boPairBoxInt (m i.castSucc) (m j.castSucc) ≤ 0 := by
    intro i j
    by_contra hpos; push Not at hpos
    let p : Fin n × Fin n := if i ≤ j then (i, j) else (j, i)
    have hp_mem : p ∈ pairsLE n := by
      unfold pairsLE p; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hle : i ≤ j
      · simp [hle]
      · simp [hle, le_of_not_ge hle]
    have hsym : pairBit p.1 p.2 = pairBit i j := by
      funext S; unfold p pairBit; by_cases hij : i ≤ j
      · simp [hij]
      · simp [hij, or_comm]
    have hp_ge1 : (1 : ℝ) ≤ ingletonExpr (pairBit p.1 p.2) C D A B := by
      have hp_eq := pairBit_ingleton_eq_int i j A B C D
      dsimp only at hp_eq
      rw [hsym, hp_eq]
      exact_mod_cast (show (1 : Int) ≤ boPairBoxInt (m i.castSucc) (m j.castSucc) by omega)
    have hW_ge1 : (1 : ℝ) ≤ ingletonExpr (pairSumVecLE n) C D A B := by
      rw [hsumW]
      exact hp_ge1.trans (Finset.single_le_sum hterm_nn hp_mem)
    linarith
  -- Encode the 10 `deltaAccessVec` Booleans into `bits < 1024` and secret mask `ms < 16`!
  let Svec : Nat → Finset (Fin (n + 1)) := fun idx =>
    match idx with
    | 0 => C | 1 => D | 2 => A ∪ B | 3 => C ∪ A | 4 => D ∪ A
    | 5 => C ∪ B | 6 => D ∪ B | 7 => C ∪ D | 8 => C ∪ D ∪ A | _ => C ∪ D ∪ B
  let dBool (idx : Nat) : Bool := decide (secretIdx n ∈ Svec idx ∨ Γ.auth (projPart (Svec idx)))
  let bits : Nat := ∑ idx ∈ Finset.range 10, if dBool idx then 2 ^ idx else 0
  let ms : Nat := m (secretIdx n)
  have hbit_eq : ∀ idx < 10, boBit bits idx = dBool idx := fun idx hidx =>
    boBit_range10_eq dBool idx hidx
  have hbits_lt : bits < 1024 := boSum_range10_lt dBool
  have hS_mask : ∀ idx < 10, ∀ x : Fin (n + 1),
      x ∈ Svec idx ↔ (boGetSet boBoxSets idx &&& m x) ≠ 0 := fun idx hidx x =>
    box_Svec_mask A B C D idx hidx x
  have hmono : boMonoCheck boBoxSets bits = true := by
    unfold boMonoCheck
    rw [List.all_eq_true]; intro i hi; rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    rw [hbit_eq i hi', hbit_eq j hj']
    by_cases hsubm : (boGetSet boBoxSets i &&& boGetSet boBoxSets j) == boGetSet boBoxSets i
    · by_cases hbi : dBool i = true
      · have hsubS : Svec i ⊆ Svec j := fun x hx => by
          rw [hS_mask i hi' x] at hx; rw [hS_mask j hj' x]
          have hbe : (boGetSet boBoxSets i &&& boGetSet boBoxSets j) = boGetSet boBoxSets i :=
            beq_iff_eq.mp hsubm
          intro hz; apply hx
          rw [← hbe, Nat.and_assoc, hz, Nat.and_zero]
        have hbj : dBool j = true := by
          unfold dBool at hbi ⊢; rw [decide_eq_true_eq] at hbi ⊢
          rcases hbi with hs | ha
          · exact Or.inl (hsubS hs)
          · exact Or.inr (Γ.mono (projPart_mono hsubS) ha)
        simp [hsubm, hbi, hbj]
      · simp [hbi]
    · simp [hsubm]
  have hms_con : boMsConsistent boBoxSets bits ms = true := by
    unfold boMsConsistent; rw [List.all_eq_true]; intro i hi
    have hi' := List.mem_range.mp hi
    rw [hbit_eq i hi']
    by_cases hnz : (boGetSet boBoxSets i &&& ms) != 0
    · have hs : secretIdx n ∈ Svec i := (hS_mask i hi' (secretIdx n)).mpr (by simpa using hnz)
      have hbi : dBool i = true := by unfold dBool; rw [decide_eq_true_eq]; exact Or.inl hs
      simp [hbi]
    · simp [hnz]
  have hneg_b : boBoxNeg bits = true := by
    have hd_val : ∀ idx < 10, deltaAccessVec Γ (Svec idx) = if boBit bits idx then 1 else 0 := by
      intro idx hidx; rw [hbit_eq idx hidx]; unfold deltaAccessVec dBool
      by_cases h : secretIdx n ∈ Svec idx ∨ Γ.auth (projPart (Svec idx)) <;> simp [h]
    have hd_neg : ingletonExpr (deltaAccessVec Γ) C D A B < 0 := by
      have hW_nn : 0 ≤ ingletonExpr (pairSumVecLE n) C D A B := by
        rw [hsumW]; exact Finset.sum_nonneg hterm_nn
      linarith
    unfold ingletonExpr condMutualInfo mutualInfo at hd_neg
    have h0 := hd_val 0 (by omega); have h1 := hd_val 1 (by omega)
    have h2 := hd_val 2 (by omega); have h3 := hd_val 3 (by omega)
    have h4 := hd_val 4 (by omega); have h5 := hd_val 5 (by omega)
    have h6 := hd_val 6 (by omega); have h7 := hd_val 7 (by omega)
    have h8 := hd_val 8 (by omega); have h9 := hd_val 9 (by omega)
    simp only [Svec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hd_neg
    unfold boBoxNeg; rw [decide_eq_true_eq]
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
  -- Apply `beimel_orlov_clique_witness_decide`!
  have hcov0 := beimel_orlov_clique_witness_decide.1
  unfold boBoxCoverCheck at hcov0
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hcov0
    (bits / 32) (List.mem_range.mpr (by omega))) (bits % 32) (List.mem_range.mpr (by omega))
  have hdiv : bits / 32 * 32 + bits % 32 = bits := by omega
  rw [hdiv] at hcov
  simp only [hmono, hneg_b, Bool.and_self, ↓reduceIte] at hcov
  have hcov_ms := List.all_eq_true.mp hcov ms (List.mem_range.mpr (hm_lt (secretIdx n)))
  simp only [hms_con, ↓reduceIte, List.any_eq_true] at hcov_ms
  rcases hcov_ms with ⟨t, ht_mem, ht_holds⟩
  have hpick : ∀ p : Nat × Nat, p.1 < 10 → p.2 < 10 →
      (boBit bits p.1 && ((boGetSet boBoxSets p.1 &&& ms) == 0) && !boBit bits p.2) = true →
      ∃ i : Fin n, (boGetSet boBoxSets p.1 &&& m i.castSucc) ≠ 0 ∧
        (boGetSet boBoxSets p.2 &&& m i.castSucc) = 0 := by
    intro p hp1 hp2 hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    rcases hok with ⟨⟨hba, hms0⟩, hbb⟩
    rw [hbit_eq p.1 hp1] at hba; rw [hbit_eq p.2 hp2] at hbb
    have hns : secretIdx n ∉ Svec p.1 := fun hs =>
      (hS_mask p.1 hp1 (secretIdx n)).mp hs hms0
    have ha1 : Γ.auth (projPart (Svec p.1)) := by
      unfold dBool at hba; rw [decide_eq_true_eq] at hba
      exact hba.resolve_left hns
    have ha2 : ¬ Γ.auth (projPart (Svec p.2)) := by
      intro h; unfold dBool at hbb
      have : decide (secretIdx n ∈ Svec p.2 ∨ Γ.auth (projPart (Svec p.2))) = true :=
        decide_eq_true (Or.inr h)
      rw [this] at hbb; cases hbb
    have hnsub : ¬ projPart (Svec p.1) ⊆ projPart (Svec p.2) := fun hs => ha2 (Γ.mono hs ha1)
    rw [Finset.not_subset] at hnsub
    rcases hnsub with ⟨i, hi1, hi2⟩
    refine ⟨i, (hS_mask p.1 hp1 i.castSucc).mp ((mem_projPart _ i).mp hi1), ?_⟩
    by_contra hnz
    exact hi2 ((mem_projPart _ i).mpr ((hS_mask p.2 hp2 i.castSucc).mpr hnz))
  have ht_lt : t.1.1 < 10 ∧ t.1.2 < 10 ∧ t.2.1.1 < 10 ∧ t.2.1.2 < 10 ∧
      t.2.2.1.1 < 10 ∧ t.2.2.1.2 < 10 ∧ t.2.2.2.1 < 10 ∧ t.2.2.2.2 < 10 := by
    have : ∀ u ∈ boBoxTuples, u.1.1 < 10 ∧ u.1.2 < 10 ∧ u.2.1.1 < 10 ∧ u.2.1.2 < 10 ∧
        u.2.2.1.1 < 10 ∧ u.2.2.1.2 < 10 ∧ u.2.2.2.1 < 10 ∧ u.2.2.2.2 < 10 := by decide
    exact this t ht_mem
  unfold boTupleHolds at ht_holds
  simp only [Bool.and_eq_true] at ht_holds
  obtain ⟨i1, hi1a, hi1b⟩ := hpick t.1 ht_lt.1 ht_lt.2.1 (by simp [ht_holds.1.1.1])
  obtain ⟨i2, hi2a, hi2b⟩ := hpick t.2.1 ht_lt.2.2.1 ht_lt.2.2.2.1 (by simp [ht_holds.1.1.2])
  obtain ⟨i3, hi3a, hi3b⟩ := hpick t.2.2.1 ht_lt.2.2.2.2.1 ht_lt.2.2.2.2.2.1 (by simp [ht_holds.1.2])
  obtain ⟨i4, hi4a, hi4b⟩ := hpick t.2.2.2 ht_lt.2.2.2.2.2.2.1 ht_lt.2.2.2.2.2.2.2 (by simp [ht_holds.2])
  have hpos0 := beimel_orlov_clique_witness_decide.2.1
  unfold boBoxTuplesPos at hpos0
  have hpos := List.all_eq_true.mp hpos0 t ht_mem
  unfold boTupleForcesPos at hpos
  have hc1 : m i1.castSucc ∈ (List.range 16).filter fun x =>
      (boGetSet boBoxSets t.1.1 &&& x) != 0 && (boGetSet boBoxSets t.1.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi1a, hi1b]⟩
  have hc2 : m i2.castSucc ∈ (List.range 16).filter fun x =>
      (boGetSet boBoxSets t.2.1.1 &&& x) != 0 && (boGetSet boBoxSets t.2.1.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi2a, hi2b]⟩
  have hc3 : m i3.castSucc ∈ (List.range 16).filter fun x =>
      (boGetSet boBoxSets t.2.2.1.1 &&& x) != 0 && (boGetSet boBoxSets t.2.2.1.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi3a, hi3b]⟩
  have hc4 : m i4.castSucc ∈ (List.range 16).filter fun x =>
      (boGetSet boBoxSets t.2.2.2.1 &&& x) != 0 && (boGetSet boBoxSets t.2.2.2.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi4a, hi4b]⟩
  have h12 := List.all_eq_true.mp (List.all_eq_true.mp hpos _ hc1) _ hc2
  dsimp only at h12
  have hz12 : decide (0 < boPairBoxInt (m i1.castSucc) (m i2.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i1 i2]
  simp only [hz12, Bool.false_eq_true, ↓reduceIte] at h12
  have h123 := List.all_eq_true.mp h12 _ hc3
  have hz13 : decide (0 < boPairBoxInt (m i1.castSucc) (m i3.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i1 i3]
  have hz23 : decide (0 < boPairBoxInt (m i2.castSucc) (m i3.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i2 i3]
  simp only [hz13, hz23, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h123
  have h1234 := List.all_eq_true.mp h123 _ hc4
  have hz14 : decide (0 < boPairBoxInt (m i1.castSucc) (m i4.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i1 i4]
  have hz24 : decide (0 < boPairBoxInt (m i2.castSucc) (m i4.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i2 i4]
  have hz34 : decide (0 < boPairBoxInt (m i3.castSucc) (m i4.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i3 i4]
  simp only [hz14, hz24, hz34, Bool.or_self, Bool.false_eq_true] at h1234

/-- Every `4`-subset pullback of `boVecLE 3 Γ` lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`
(combining `boVec3_ingleton_nonneg` with `ingletonCone4_eq_subspaceRankCone4`). -/
theorem boVec3_pullback4_mem_almostEntropic {n : Nat} (Γ : AccessStructure n)
    (f : Fin 4 → Finset (Fin (n + 1))) :
    SubspaceRankCone 4 (pullbackVec (boVecLE 3 Γ) f) ∧
      pullbackVec (boVecLE 3 Γ) f ∈ AlmostEntropicCone 4 := by
  have hpm : IsPolymatroid (pullbackVec (boVecLE 3 Γ) f) :=
    (boVecLE_isSecretSharingPolymatroid (by norm_num) Γ).isPolymatroid.pullback f
  have hL : SubspaceRankCone 4 (pullbackVec (boVecLE 3 Γ) f) := by
    rw [ingletonCone4_eq_subspaceRankCone4]
    refine ⟨hpm, fun i j k l _ _ _ _ _ _ => ?_⟩
    have heq : ingletonExpr (pullbackVec (boVecLE 3 Γ) f) {i} {j} {k} {l} =
        ingletonExpr (boVecLE 3 Γ) (f i) (f j) (f k) (f l) := by
      unfold ingletonExpr condMutualInfo mutualInfo pullbackVec
      simp only [Finset.union_biUnion, Finset.singleton_biUnion]
    rw [heq]; exact boVec3_ingleton_nonneg Γ (f k) (f l) (f i) (f j)
  exact ⟨hL, subspaceRankCone_subset_almostEntropic hL⟩

/-- For EVERY `n`, EVERY `AccessStructure n`, and EVERY `5` subsets `A, B, C, D, E ⊆ Fin (n + 1)`,
`boVecLE 3 Γ` satisfies Kinser's five-subspace inequality `0 ≤ kinser5Expr (boVecLE 3 Γ) A B C D E`. -/
theorem boVec3_kinser5_nonneg {n : Nat} (Γ : AccessStructure n)
    (A B C D E : Finset (Fin (n + 1))) :
    0 ≤ kinser5Expr (boVecLE 3 Γ) A B C D E := by
  classical
  have hsplit : kinser5Expr (boVecLE 3 Γ) A B C D E =
      3 * kinser5Expr (pairSumVecLE n) A B C D E + kinser5Expr (deltaAccessVec Γ) A B C D E := by
    unfold boVecLE kinser5Expr; ring
  have hsumW : kinser5Expr (pairSumVecLE n) A B C D E =
      ∑ p ∈ pairsLE n, kinser5Expr (pairBit p.1 p.2) A B C D E := by
    unfold pairSumVecLE kinser5Expr
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hterm_nn : ∀ p ∈ pairsLE n, 0 ≤ kinser5Expr (pairBit p.1 p.2) A B C D E := fun p _ =>
    kinser5_ineq_subspaceRankCone (pairBit_mem_subspaceRankCone p.1 p.2) A B C D E
  have hd_lb : -3 ≤ kinser5Expr (deltaAccessVec Γ) A B C D E := by
    unfold kinser5Expr
    have hc1 := deltaAccessVec_mono Γ (Finset.subset_union_left (s₁ := A) (s₂ := D))
    have hc2 := deltaAccessVec_mono Γ (Finset.subset_union_left (s₁ := B) (s₂ := E))
    have b1 := deltaAccessVec_bounds Γ (A ∪ B ∪ C)
    have b2 := deltaAccessVec_bounds Γ (B ∪ C ∪ D)
    have b3 := deltaAccessVec_bounds Γ (A ∪ C ∪ E)
    have b4 := deltaAccessVec_bounds Γ (C ∪ D ∪ E)
    have b5 := deltaAccessVec_bounds Γ (A ∪ B ∪ C ∪ D)
    have b6 := deltaAccessVec_bounds Γ (A ∪ B ∪ C ∪ E)
    linarith
  by_contra hneg; push Not at hneg
  let m (x : Fin (n + 1)) : Nat :=
    (if x ∈ A then 1 else 0) + (if x ∈ B then 2 else 0) +
    (if x ∈ C then 4 else 0) + (if x ∈ D then 8 else 0) + (if x ∈ E then 16 else 0)
  have hm_lt : ∀ x : Fin (n + 1), m x < 32 := fun x => by unfold m; split_ifs <;> omega
  have hall_zero : ∀ i j : Fin n, boPairK5Int (m i.castSucc) (m j.castSucc) ≤ 0 := by
    intro i j
    by_contra hpos; push Not at hpos
    let p : Fin n × Fin n := if i ≤ j then (i, j) else (j, i)
    have hp_mem : p ∈ pairsLE n := by
      unfold pairsLE p; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hle : i ≤ j
      · simp [hle]
      · simp [hle, le_of_not_ge hle]
    have hsym : pairBit p.1 p.2 = pairBit i j := by
      funext S; unfold p pairBit; by_cases hij : i ≤ j
      · simp [hij]
      · simp [hij, or_comm]
    have hp_ge1 : (1 : ℝ) ≤ kinser5Expr (pairBit p.1 p.2) A B C D E := by
      have hp_eq := pairBit_kinser5_eq_int i j A B C D E
      dsimp only at hp_eq
      rw [hsym, hp_eq]
      exact_mod_cast (show (1 : Int) ≤ boPairK5Int (m i.castSucc) (m j.castSucc) by omega)
    have hW_ge1 : (1 : ℝ) ≤ kinser5Expr (pairSumVecLE n) A B C D E := by
      rw [hsumW]
      exact hp_ge1.trans (Finset.single_le_sum hterm_nn hp_mem)
    linarith
  let Svec : Nat → Finset (Fin (n + 1)) := fun idx =>
    match idx with
    | 0 => A | 1 => B | 2 => C ∪ D ∪ E | 3 => A ∪ B ∪ C ∪ D | 4 => A ∪ B ∪ C ∪ E
    | 5 => A ∪ B ∪ C | 6 => A ∪ D | 7 => B ∪ C ∪ D | 8 => B ∪ E | _ => A ∪ C ∪ E
  let dBool (idx : Nat) : Bool := decide (secretIdx n ∈ Svec idx ∨ Γ.auth (projPart (Svec idx)))
  let bits : Nat := ∑ idx ∈ Finset.range 10, if dBool idx then 2 ^ idx else 0
  let ms : Nat := m (secretIdx n)
  have hbit_eq : ∀ idx < 10, boBit bits idx = dBool idx := fun idx hidx =>
    boBit_range10_eq dBool idx hidx
  have hbits_lt : bits < 1024 := boSum_range10_lt dBool
  have hS_mask : ∀ idx < 10, ∀ x : Fin (n + 1),
      x ∈ Svec idx ↔ (boGetSet boK5Sets idx &&& m x) ≠ 0 := by
    intro idx hidx x
    have hcase : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨
        idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 ∨ idx = 9 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [Svec, boGetSet, boK5Sets, m] using mask5_bit_iff A B C D E x true false false false false
    · simpa [Svec, boGetSet, boK5Sets, m] using mask5_bit_iff A B C D E x false true false false false
    · simpa [Svec, boGetSet, boK5Sets, m, or_assoc] using
        mask5_bit_iff A B C D E x false false true true true
    · simpa [Svec, boGetSet, boK5Sets, m, or_assoc] using
        mask5_bit_iff A B C D E x true true true true false
    · simpa [Svec, boGetSet, boK5Sets, m, or_assoc] using
        mask5_bit_iff A B C D E x true true true false true
    · simpa [Svec, boGetSet, boK5Sets, m, or_assoc] using
        mask5_bit_iff A B C D E x true true true false false
    · simpa [Svec, boGetSet, boK5Sets, m] using mask5_bit_iff A B C D E x true false false true false
    · simpa [Svec, boGetSet, boK5Sets, m, or_assoc] using
        mask5_bit_iff A B C D E x false true true true false
    · simpa [Svec, boGetSet, boK5Sets, m] using mask5_bit_iff A B C D E x false true false false true
    · simpa [Svec, boGetSet, boK5Sets, m, or_assoc] using
        mask5_bit_iff A B C D E x true false true false true
  have hmono : boMonoCheck boK5Sets bits = true := by
    unfold boMonoCheck; rw [List.all_eq_true]; intro i hi; rw [List.all_eq_true]; intro j hj
    have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
    rw [hbit_eq i hi', hbit_eq j hj']
    by_cases hsubm : (boGetSet boK5Sets i &&& boGetSet boK5Sets j) == boGetSet boK5Sets i
    · by_cases hbi : dBool i = true
      · have hsubS : Svec i ⊆ Svec j := fun x hx => by
          rw [hS_mask i hi' x] at hx; rw [hS_mask j hj' x]
          have hbe : (boGetSet boK5Sets i &&& boGetSet boK5Sets j) = boGetSet boK5Sets i :=
            beq_iff_eq.mp hsubm
          intro hz; apply hx; rw [← hbe, Nat.and_assoc, hz, Nat.and_zero]
        have hbj : dBool j = true := by
          unfold dBool at hbi ⊢; rw [decide_eq_true_eq] at hbi ⊢
          rcases hbi with hs | ha
          · exact Or.inl (hsubS hs)
          · exact Or.inr (Γ.mono (projPart_mono hsubS) ha)
        simp [hsubm, hbi, hbj]
      · simp [hbi]
    · simp [hsubm]
  have hms_con : boMsConsistent boK5Sets bits ms = true := by
    unfold boMsConsistent; rw [List.all_eq_true]; intro i hi
    have hi' := List.mem_range.mp hi; rw [hbit_eq i hi']
    by_cases hnz : (boGetSet boK5Sets i &&& ms) != 0
    · have hs : secretIdx n ∈ Svec i := (hS_mask i hi' (secretIdx n)).mpr (by simpa using hnz)
      have hbi : dBool i = true := by unfold dBool; rw [decide_eq_true_eq]; exact Or.inl hs
      simp [hbi]
    · simp [hnz]
  have hneg_b : boK5Neg bits = true := by
    have hd_val : ∀ idx < 10, deltaAccessVec Γ (Svec idx) = if boBit bits idx then 1 else 0 := by
      intro idx hidx; rw [hbit_eq idx hidx]; unfold deltaAccessVec dBool
      by_cases h : secretIdx n ∈ Svec idx ∨ Γ.auth (projPart (Svec idx)) <;> simp [h]
    have hd_neg : kinser5Expr (deltaAccessVec Γ) A B C D E < 0 := by
      have hW_nn : 0 ≤ kinser5Expr (pairSumVecLE n) A B C D E := by
        rw [hsumW]; exact Finset.sum_nonneg hterm_nn
      linarith
    unfold kinser5Expr at hd_neg
    have h0 := hd_val 0 (by omega); have h1 := hd_val 1 (by omega)
    have h2 := hd_val 2 (by omega); have h3 := hd_val 3 (by omega)
    have h4 := hd_val 4 (by omega); have h5 := hd_val 5 (by omega)
    have h6 := hd_val 6 (by omega); have h7 := hd_val 7 (by omega)
    have h8 := hd_val 8 (by omega); have h9 := hd_val 9 (by omega)
    simp only [Svec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at hd_neg
    unfold boK5Neg; rw [decide_eq_true_eq]
    rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
  have hcov0 := beimel_orlov_clique_witness_decide.2.2.1
  unfold boK5CoverCheck at hcov0
  have hcov := List.all_eq_true.mp (List.all_eq_true.mp hcov0
    (bits / 32) (List.mem_range.mpr (by omega))) (bits % 32) (List.mem_range.mpr (by omega))
  have hdiv : bits / 32 * 32 + bits % 32 = bits := by omega
  rw [hdiv] at hcov
  simp only [hmono, hneg_b, Bool.and_self, ↓reduceIte] at hcov
  have hcov_ms := List.all_eq_true.mp hcov ms (List.mem_range.mpr (hm_lt (secretIdx n)))
  simp only [hms_con, ↓reduceIte, List.any_eq_true] at hcov_ms
  rcases hcov_ms with ⟨t, ht_mem, ht_holds⟩
  have hpick : ∀ p : Nat × Nat, p.1 < 10 → p.2 < 10 →
      (boBit bits p.1 && ((boGetSet boK5Sets p.1 &&& ms) == 0) && !boBit bits p.2) = true →
      ∃ i : Fin n, (boGetSet boK5Sets p.1 &&& m i.castSucc) ≠ 0 ∧
        (boGetSet boK5Sets p.2 &&& m i.castSucc) = 0 := by
    intro p hp1 hp2 hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
    rcases hok with ⟨⟨hba, hms0⟩, hbb⟩
    rw [hbit_eq p.1 hp1] at hba; rw [hbit_eq p.2 hp2] at hbb
    have hns : secretIdx n ∉ Svec p.1 := fun hs =>
      (hS_mask p.1 hp1 (secretIdx n)).mp hs hms0
    have ha1 : Γ.auth (projPart (Svec p.1)) := by
      unfold dBool at hba; rw [decide_eq_true_eq] at hba
      exact hba.resolve_left hns
    have ha2 : ¬ Γ.auth (projPart (Svec p.2)) := by
      intro h; unfold dBool at hbb
      have : decide (secretIdx n ∈ Svec p.2 ∨ Γ.auth (projPart (Svec p.2))) = true :=
        decide_eq_true (Or.inr h)
      rw [this] at hbb; cases hbb
    have hnsub : ¬ projPart (Svec p.1) ⊆ projPart (Svec p.2) := fun hs => ha2 (Γ.mono hs ha1)
    rw [Finset.not_subset] at hnsub
    rcases hnsub with ⟨i, hi1, hi2⟩
    refine ⟨i, (hS_mask p.1 hp1 i.castSucc).mp ((mem_projPart _ i).mp hi1), ?_⟩
    by_contra hnz
    exact hi2 ((mem_projPart _ i).mpr ((hS_mask p.2 hp2 i.castSucc).mpr hnz))
  have ht_lt : t.1.1 < 10 ∧ t.1.2 < 10 ∧ t.2.1.1 < 10 ∧ t.2.1.2 < 10 ∧
      t.2.2.1.1 < 10 ∧ t.2.2.1.2 < 10 ∧ t.2.2.2.1 < 10 ∧ t.2.2.2.2 < 10 := by
    have : ∀ u ∈ boK5Tuples, u.1.1 < 10 ∧ u.1.2 < 10 ∧ u.2.1.1 < 10 ∧ u.2.1.2 < 10 ∧
        u.2.2.1.1 < 10 ∧ u.2.2.1.2 < 10 ∧ u.2.2.2.1 < 10 ∧ u.2.2.2.2 < 10 := by decide
    exact this t ht_mem
  unfold boTupleHolds at ht_holds
  simp only [Bool.and_eq_true] at ht_holds
  obtain ⟨i1, hi1a, hi1b⟩ := hpick t.1 ht_lt.1 ht_lt.2.1 (by simp [ht_holds.1.1.1])
  obtain ⟨i2, hi2a, hi2b⟩ := hpick t.2.1 ht_lt.2.2.1 ht_lt.2.2.2.1 (by simp [ht_holds.1.1.2])
  obtain ⟨i3, hi3a, hi3b⟩ := hpick t.2.2.1 ht_lt.2.2.2.2.1 ht_lt.2.2.2.2.2.1 (by simp [ht_holds.1.2])
  obtain ⟨i4, hi4a, hi4b⟩ := hpick t.2.2.2 ht_lt.2.2.2.2.2.2.1 ht_lt.2.2.2.2.2.2.2 (by simp [ht_holds.2])
  have hpos0 := beimel_orlov_clique_witness_decide.2.2.2
  unfold boK5TuplesPos at hpos0
  have hpos := List.all_eq_true.mp hpos0 t ht_mem
  unfold boTupleForcesPos at hpos
  have hc1 : m i1.castSucc ∈ (List.range 32).filter fun x =>
      (boGetSet boK5Sets t.1.1 &&& x) != 0 && (boGetSet boK5Sets t.1.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi1a, hi1b]⟩
  have hc2 : m i2.castSucc ∈ (List.range 32).filter fun x =>
      (boGetSet boK5Sets t.2.1.1 &&& x) != 0 && (boGetSet boK5Sets t.2.1.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi2a, hi2b]⟩
  have hc3 : m i3.castSucc ∈ (List.range 32).filter fun x =>
      (boGetSet boK5Sets t.2.2.1.1 &&& x) != 0 && (boGetSet boK5Sets t.2.2.1.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi3a, hi3b]⟩
  have hc4 : m i4.castSucc ∈ (List.range 32).filter fun x =>
      (boGetSet boK5Sets t.2.2.2.1 &&& x) != 0 && (boGetSet boK5Sets t.2.2.2.2 &&& x) == 0 := by
    rw [List.mem_filter]; exact ⟨List.mem_range.mpr (hm_lt _), by simp [hi4a, hi4b]⟩
  have h12 := List.all_eq_true.mp (List.all_eq_true.mp hpos _ hc1) _ hc2
  dsimp only at h12
  have hz12 : decide (0 < boPairK5Int (m i1.castSucc) (m i2.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i1 i2]
  simp only [hz12, Bool.false_eq_true, ↓reduceIte] at h12
  have h123 := List.all_eq_true.mp h12 _ hc3
  have hz13 : decide (0 < boPairK5Int (m i1.castSucc) (m i3.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i1 i3]
  have hz23 : decide (0 < boPairK5Int (m i2.castSucc) (m i3.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i2 i3]
  simp only [hz13, hz23, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h123
  have h1234 := List.all_eq_true.mp h123 _ hc4
  have hz14 : decide (0 < boPairK5Int (m i1.castSucc) (m i4.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i1 i4]
  have hz24 : decide (0 < boPairK5Int (m i2.castSucc) (m i4.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i2 i4]
  have hz34 : decide (0 < boPairK5Int (m i3.castSucc) (m i4.castSucc)) = false := by
    rw [decide_eq_false_iff_not]; linarith [hall_zero i3 i4]
  simp only [hz14, hz24, hz34, Bool.or_self, Bool.false_eq_true] at h1234

/-- **Beimel–Orlov (`'11`) Universal `O(n)` Ceiling (`beimel_orlov_linear_ceiling`):**
For EVERY `n ≥ 1` and EVERY monotone `AccessStructure n`, `h := boVecLE 3 Γ` realizes `Γ` with
linear share ratio `shareRatio hn h ≤ 4 * n` (`1 / (4 * n) ≤ infoRate hn h`), AND:
1. Every `4`-subset pullback of `h` lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`, so `h`
   simultaneously obeys **every** `4`-variable Shannon, Ingleton, Zhang–Yeung, Matúš `M_s^{(A)}`,
   Matúš `M_s^{(C)}`, and arbitrary linear inequality valid on `AlmostEntropicCone 4`;
2. `h` simultaneously obeys **every** `5`-subset `Kinser_5` inequality `0 ≤ kinser5Expr h A B C D E`.
Consequently, no combination of Shannon inequalities, all `4`-variable non-Shannon inequalities, and
all `5`-variable `Kinser_5` inequalities can prove a secret-sharing share-ratio lower bound
exceeding `4 * n = O(n)` (`Beimel–Orlov '11`, `doi:10.1109/TIT.2011.2162183`). -/
theorem beimel_orlov_linear_ceiling {n : Nat} (hn : 0 < n) (Γ : AccessStructure n) :
    ∃ h : EntropyVec (n + 1),
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ 4 * (n : ℝ) ∧
      (1 : ℝ) / (4 * (n : ℝ)) ≤ infoRate hn h ∧
      (∀ f : Fin 4 → Finset (Fin (n + 1)),
        SubspaceRankCone 4 (pullbackVec h f) ∧ pullbackVec h f ∈ AlmostEntropicCone 4) ∧
      (∀ (c : Finset (Fin 4) → ℝ),
        (∀ g ∈ AlmostEntropicCone 4, 0 ≤ ∑ S : Finset (Fin 4), c S * g S) →
        ∀ f : Fin 4 → Finset (Fin (n + 1)),
          0 ≤ ∑ S : Finset (Fin 4), c S * pullbackVec h f S) ∧
      (∀ A B C D : Finset (Fin (n + 1)),
        0 ≤ ingletonExpr h C D A B ∧ 0 ≤ zhangYeungExpr h A B C D ∧
        ∀ s : Nat, 0 ≤ matusAExpr s h A B C D ∧ 0 ≤ matusCExpr s h A B C D) ∧
      (∀ A B C D E : Finset (Fin (n + 1)), 0 ≤ kinser5Expr h A B C D E) := by
  let h := boVecLE 3 Γ
  have hss := boVecLE_isSecretSharingPolymatroid (by norm_num : (1 : ℝ) ≤ 3) Γ
  have hsr := boVecLE_shareRatio_le hn (by norm_num : (1 : ℝ) ≤ 3) Γ
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hsr
  refine ⟨h, hss, hsr.1, hsr.2, fun f => boVec3_pullback4_mem_almostEntropic Γ f,
    fun c hc f => hc _ (boVec3_pullback4_mem_almostEntropic Γ f).2, ?_,
    fun A B C D E => boVec3_kinser5_nonneg Γ A B C D E⟩
  intro A B C D
  let f : Fin 4 → Finset (Fin (n + 1)) := fun k =>
    match k.1 with | 0 => A | 1 => B | 2 => C | _ => D
  have hf := (boVec3_pullback4_mem_almostEntropic Γ f).2
  have hpb_zy : zhangYeungExpr (pullbackVec h f) {0} {1} {2} {3} = zhangYeungExpr h A B C D := by
    unfold zhangYeungExpr ingletonExpr condMutualInfo mutualInfo pullbackVec
    simp only [Finset.union_biUnion, Finset.singleton_biUnion]; rfl
  have hpb_mA : ∀ s, matusAExpr s (pullbackVec h f) {0} {1} {2} {3} = matusAExpr s h A B C D := by
    intro s; unfold matusAExpr ingletonExpr condMutualInfo mutualInfo pullbackVec
    simp only [Finset.union_biUnion, Finset.singleton_biUnion]; rfl
  have hpb_mC : ∀ s, matusCExpr s (pullbackVec h f) {0} {1} {2} {3} = matusCExpr s h A B C D := by
    intro s; unfold matusCExpr ingletonExpr condMutualInfo mutualInfo pullbackVec
    simp only [Finset.union_biUnion, Finset.singleton_biUnion]; rfl
  refine ⟨boVec3_ingleton_nonneg Γ A B C D,
    hpb_zy ▸ zhangYeung_ineq_almostEntropic hf {0} {1} {2} {3}, fun s =>
      ⟨hpb_mA s ▸ matusA_ineq_almostEntropic s hf {0} {1} {2} {3},
       hpb_mC s ▸ matusC_ineq_almostEntropic s hf {0} {1} {2} {3}⟩⟩

end BeimelOrlovLinearCeiling

/-! ## Section 6: `AKNS '17/'25` `PANDA` Zhang–Yeung `N^{1/11}` Join-Size Gap (`43/11` vs `4`) -/

section PandaJoinSizeGap

/-- The `4`-variable Vámos database degree and functional-dependency constraint system
(`AKNS '17/'25`, `doi:10.1145/3034786.3056105`, `doi:10.46298/theoretics.25.12`) with attributes
`0 = A, 1 = B, 2 = C, 3 = D`. -/
structure IsPandaVamosInstance (h : EntropyVec 4) : Prop where
  -- Pairwise bag-size bounds (`log_N |R_e| ≤ 3`).
  hAC : h {0, 2} ≤ 3
  hAD : h {0, 3} ≤ 3
  hBC : h {1, 2} ≤ 3
  hBD : h {1, 3} ≤ 3
  hCD : h {2, 3} ≤ 3
  -- Unary domain bound (`log_N |Dom(B)| ≤ 2`).
  hB : h {1} ≤ 2
  -- Conditional degree bounds (`H(A, C, D | C) ≤ 2` and `H(A, C, D | D) ≤ 2`).
  degC : h {0, 2, 3} - h {2} ≤ 2
  degD : h {0, 2, 3} - h {3} ≤ 2
  -- Functional dependencies `A, B → A, B, C, D`, `A, C, D → A, B, C, D`, `B, C, D → A, B, C, D`.
  fdAB : h {0, 1} = h Finset.univ
  fdACD : h {0, 2, 3} = h Finset.univ
  fdBCD : h {1, 2, 3} = h Finset.univ

/-- **Almost-Entropic `PANDA` Upper Bound (`panda_almostEntropic_upper_bound`):**
Every `h ∈ AlmostEntropicCone 4` obeying `IsPandaVamosInstance h` satisfies `h Finset.univ ≤ 43 / 11`
(by adding `zhangYeung_ineq_almostEntropic` and submodularity `h {0} + h {1} ≥ h {0, 1}`). -/
theorem panda_almostEntropic_upper_bound {h : EntropyVec 4} (halm : h ∈ AlmostEntropicCone 4)
    (hp : IsPandaVamosInstance h) : h Finset.univ ≤ (43 : ℝ) / 11 := by
  have hpm := almostEntropic_subset_polymatroid 4 halm
  have hzy := zhangYeung_ineq_almostEntropic halm {0} {1} {2} {3}
  have hsub := hpm.submod {0} {1}
  unfold zhangYeungExpr ingletonExpr condMutualInfo mutualInfo at hzy
  have hu1 : ({2} : Finset (Fin 4)) ∪ {0} = {0, 2} := by decide
  have hu2 : ({3} : Finset (Fin 4)) ∪ {0} = {0, 3} := by decide
  have hu3 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {0} = {0, 2, 3} := by decide
  have hu4 : ({2} : Finset (Fin 4)) ∪ {1} = {1, 2} := by decide
  have hu5 : ({3} : Finset (Fin 4)) ∪ {1} = {1, 3} := by decide
  have hu6 : ({2} : Finset (Fin 4)) ∪ {3} ∪ {1} = {1, 2, 3} := by decide
  have hu7 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
  have hu8 : ({2} : Finset (Fin 4)) ∪ {3} = {2, 3} := by decide
  have hu9 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
  have hu10 : ({0} : Finset (Fin 4)) ∪ {2} ∪ {3} = {0, 2, 3} := by decide
  have hu11 : ({0} : Finset (Fin 4)) ∪ {2} = {0, 2} := by decide
  have hu12 : ({3} : Finset (Fin 4)) ∪ {2} = {2, 3} := by decide
  have hu13 : ({0} : Finset (Fin 4)) ∪ {3} ∪ {2} = {0, 2, 3} := by decide
  have hi01 : ({0} : Finset (Fin 4)) ∩ {1} = ∅ := by decide
  rw [hu3, hu6, hu10, hu13, hu1, hu2, hu4, hu5, hu7, hu8, hu9, hu11, hu12] at hzy
  rw [hu7, hi01, hpm.empty_eq] at hsub
  have h1 := hp.hAC; have h2 := hp.hAD; have h3 := hp.hBC; have h4 := hp.hBD; have h5 := hp.hCD
  have h6 := hp.hB; have h7 := hp.degC; have h8 := hp.degD
  have h9 := hp.fdAB; have h10 := hp.fdACD; have h11 := hp.fdBCD
  linarith

/-- The `4`-variable Vámos polymatroid `pandaVamosVec : EntropyVec 4` (`0=A, 1=B, 2=C, 3=D`)
realized directly as the `4`-block pullback of `vamosRankVec` on blocks `{0,1}, {6,7}, {2,3}, {4,5}`. -/
noncomputable def pandaVamosVec : EntropyVec 4 :=
  pullbackVec vamosRankVec (fun i : Fin 4 =>
    match i.1 with | 0 => {0, 1} | 1 => {6, 7} | 2 => {2, 3} | _ => {4, 5})

/-- **`AKNS '17/'25` `PANDA` Strict `1 / 11` Polymatroid vs. Almost-Entropic Join-Size Gap
(`panda_polymatroid_gap`):**
`pandaVamosVec ∈ PolymatroidCone 4` satisfies `IsPandaVamosInstance pandaVamosVec` with total
entropy `pandaVamosVec Finset.univ = 4 = 44 / 11`, strictly exceeding the `43 / 11` almost-entropic
ceiling `panda_almostEntropic_upper_bound` by exact gap `1 / 11` (`N^{44/11}` vs. `N^{43/11}`). -/
theorem panda_polymatroid_gap :
    pandaVamosVec ∈ PolymatroidCone 4 ∧
    IsPandaVamosInstance pandaVamosVec ∧
    pandaVamosVec Finset.univ = 4 ∧
    (∀ h ∈ AlmostEntropicCone 4, IsPandaVamosInstance h → h Finset.univ ≤ (43 : ℝ) / 11) ∧
    (43 : ℝ) / 11 < pandaVamosVec Finset.univ := by
  have hpm : IsPolymatroid pandaVamosVec := vamosRankVec_isPolymatroid.pullback _
  have heval : ∀ (S : Finset (Fin 4)) (k : Nat),
      vamosRankFormula (S.biUnion fun i : Fin 4 =>
        match i.1 with | 0 => {0, 1} | 1 => {6, 7} | 2 => {2, 3} | _ => {4, 5}) = k →
      pandaVamosVec S = (k : ℝ) := fun S k hk => by
    unfold pandaVamosVec pullbackVec vamosRankVec
    rw [vamosMatroid_rankOf_eq_formula, hk]
  have hinst : IsPandaVamosInstance pandaVamosVec :=
    { hAC := by rw [heval {0, 2} 3 (by decide)]; norm_num
      hAD := by rw [heval {0, 3} 3 (by decide)]; norm_num
      hBC := by rw [heval {1, 2} 3 (by decide)]; norm_num
      hBD := by rw [heval {1, 3} 3 (by decide)]; norm_num
      hCD := by rw [heval {2, 3} 3 (by decide)]; norm_num
      hB := by rw [heval {1} 2 (by decide)]; norm_num
      degC := by rw [heval {0, 2, 3} 4 (by decide), heval {2} 2 (by decide)]; norm_num
      degD := by rw [heval {0, 2, 3} 4 (by decide), heval {3} 2 (by decide)]; norm_num
      fdAB := by rw [heval {0, 1} 4 (by decide), heval Finset.univ 4 (by decide)]
      fdACD := by rw [heval {0, 2, 3} 4 (by decide), heval Finset.univ 4 (by decide)]
      fdBCD := by rw [heval {1, 2, 3} 4 (by decide), heval Finset.univ 4 (by decide)] }
  have huniv : pandaVamosVec Finset.univ = 4 := by
    rw [heval Finset.univ 4 (by decide)]; norm_num
  exact ⟨hpm, hinst, huniv,
    fun h halm hp => panda_almostEntropic_upper_bound halm hp, by rw [huniv]; norm_num⟩

end PandaJoinSizeGap

end PNP.VamosSecretSharingAndCsirmazBarrierCore
