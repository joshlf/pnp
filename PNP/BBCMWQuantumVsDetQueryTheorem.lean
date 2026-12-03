/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBCMWBlockSensitivityDegreeCore
import PNP.DeterministicQueryLiftingCore

/-!
# Deterministic versus Quantum Query Complexity for Total Functions (BBCMW Main Theorem)

This module proves the main theorem of Beals, Buhrman, Cleve, Mosca, and de Wolf (*J. ACM*
48(4):778–797, 2001): for every **total** Boolean function, deterministic and quantum query
complexity are polynomially related, `D(f) = O(Q_2(f)^6)` and `D(f) = O(Q_E(f)^4)`.  It also
formalizes the Deutsch–Jozsa promise problem, which shows that totality cannot be dropped.

## Main results

* `exists_certificate_le_sens_mul_bsAt` (Nisan 1991 / BBCMW Lemma 3.4): every input has a
  certificate of size at most `s(f) · bs(f, x)`, so `C(f) ≤ s(f) · bs(f) ≤ bs(f)²`.
* `hasDTDepth_cert_mul_bs` (BBCMW Lemma 5.3): an explicit adaptive decision tree that repeatedly
  queries a consistent `1`-certificate gives `D(f) ≤ C(f) · bs(f) ≤ bs(f)³`.
* `hasDTDepth_bs_mul_exactDeg_sq` (Nisan–Smolensky): querying a maximal disjoint family of
  maxonomials lowers the degree, giving `D(f) ≤ bs(f) · deg(f)² ≤ deg(f)⁴`.
* `hasDTDepth_of_q2Le` and `hasDTDepth_of_qELe` (**BBCMW Main Theorem**):
  `D(f) ≤ 8000 Q_2(f)^6` and `D(f) ≤ 16 Q_E(f)^4` for total `f`.
* `deutschJozsa_exact_one_query`, `dj_det_lower_bound`, and `dj_det_upper_bound`: for the
  Deutsch–Jozsa promise problem on `2m` bits, one exact quantum query suffices while every
  deterministic decision tree needs exactly `m + 1` queries.

## Scope

All constants are explicit but not optimized.  The `O(Q_2^6)` exponent is the BBCMW bound; the
later improvement to `D(f) = O(Q_2(f)^4)` by Aaronson, Ben-David, Kothari, Rao, and Tal (2021)
relies on Huang's sensitivity theorem and is not formalized here.
-/

set_option linter.unusedSectionVars false

namespace PNP.BBCMWQuantumVsDetQueryTheorem

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore
open PNP.BBCMWBlockSensitivityDegreeCore
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem
  flipBlock_empty BlocksDisjoint HasSensitiveBlocks blocksDisjoint_singleton queried
  card_queried_le eval_eq_of_agree)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth HasDTDepth HasRelDTDepth dtSolvesRel)

/-! ## Section 1: Decision-tree combinators -/

section Trees

variable {n : ℕ} {α : Type}

/-- `HasDTDepth` respects pointwise equality of functions. -/
theorem hasDTDepth_congr {f g : Assignment n → α} {d : ℕ} (h : HasDTDepth f d)
    (hfg : ∀ x, f x = g x) : HasDTDepth g d := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht, fun x => (hc x).trans (hfg x)⟩

/-- `HasDTDepth` is monotone in the depth bound. -/
theorem hasDTDepth_mono {f : Assignment n → α} {d e : ℕ} (h : HasDTDepth f d) (hde : d ≤ e) :
    HasDTDepth f e := by
  obtain ⟨t, ht, hc⟩ := h
  exact ⟨t, ht.trans hde, hc⟩

/-- Constant functions have depth `0`. -/
theorem hasDTDepth_const {f : Assignment n → α} (h : ∀ x y, f x = f y) : HasDTDepth f 0 :=
  ⟨.leaf (f (fun _ => false)), le_rfl, fun _ => h _ _⟩

/-- **Query one variable:** if both restrictions `x_j := b` have depth `≤ d`, then `f` has depth
`≤ d + 1`. -/
theorem hasDTDepth_query (j : Fin n) {f : Assignment n → α} {d : ℕ}
    (h0 : HasDTDepth (fun x => f (Function.update x j false)) d)
    (h1 : HasDTDepth (fun x => f (Function.update x j true)) d) : HasDTDepth f (d + 1) := by
  obtain ⟨t0, hd0, hc0⟩ := h0
  obtain ⟨t1, hd1, hc1⟩ := h1
  refine ⟨.branch j (fun b => if b then t1 else t0), ?_, fun x => ?_⟩
  · show max (dtDepth t0) (dtDepth t1) + 1 ≤ d + 1
    omega
  · show (if x j then t1 else t0).eval x = f x
    cases hx : x j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hc0 x]
      show f (Function.update x j false) = f x
      rw [← hx, Function.update_eq_self]
    · simp only [↓reduceIte]
      rw [hc1 x]
      show f (Function.update x j true) = f x
      rw [← hx, Function.update_eq_self]

/-- **Query a set of variables:** if every restriction of `f` that fixes the coordinates in `K`
has depth `≤ d`, then `f` has depth `≤ |K| + d`. -/
theorem hasDTDepth_querySet (K : Finset (Fin n)) {f : Assignment n → α} {d : ℕ}
    (h : ∀ a : Assignment n, HasDTDepth (fun x => f (overwrite x K a)) d) :
    HasDTDepth f (K.card + d) := by
  classical
  induction K using Finset.induction_on generalizing f with
  | empty =>
      have h0 := hasDTDepth_congr (g := f) (h (fun _ => false)) (fun x => by
        show f (overwrite x ∅ (fun _ => false)) = f x
        congr 1)
      simpa using h0
  | insert j K hj ih =>
      rw [Finset.card_insert_of_notMem hj, Nat.add_right_comm]
      refine hasDTDepth_query j (ih fun a => ?_) (ih fun a => ?_)
      · refine hasDTDepth_congr (h (Function.update a j false)) (fun x => ?_)
        congr 1
        funext i
        by_cases hij : i = j
        · subst hij
          simp [overwrite]
        · simp [overwrite, hij]
      · refine hasDTDepth_congr (h (Function.update a j true)) (fun x => ?_)
        congr 1
        funext i
        by_cases hij : i = j
        · subst hij
          simp [overwrite]
        · simp [overwrite, hij]

/-- Every function has depth at most `n`. -/
theorem hasDTDepth_n (f : Assignment n → α) : HasDTDepth f n := by
  have h := hasDTDepth_querySet (d := 0) (f := f) Finset.univ
    (fun a => hasDTDepth_const (fun x y => by simp))
  simpa using h

/-- The deterministic query complexity `D(f)`: the least depth of a decision tree for `f`. -/
noncomputable def detDepth (f : Assignment n → α) : ℕ := by
  classical
  exact Nat.find ⟨n, hasDTDepth_n f⟩

/-- `D(f)` is attained. -/
theorem hasDTDepth_detDepth (f : Assignment n → α) : HasDTDepth f (detDepth f) := by
  classical
  unfold detDepth
  exact Nat.find_spec ⟨n, hasDTDepth_n f⟩

/-- `D(f) ≤ d` whenever some tree of depth `d` computes `f`. -/
theorem detDepth_le {f : Assignment n → α} {d : ℕ} (h : HasDTDepth f d) : detDepth f ≤ d := by
  classical
  unfold detDepth
  exact Nat.find_min' _ h

end Trees

/-! ## Section 2: Restrictions -/

section Restrictions

variable {n : ℕ}

/-- Flipping a block commutes with overwriting, up to removing the overwritten coordinates. -/
theorem overwrite_flipBlock (x a : Assignment n) (K B : Finset (Fin n)) :
    overwrite (flipBlock x B) K a = flipBlock (overwrite x K a) (B \ K) := by
  funext i
  by_cases hK : i ∈ K <;> by_cases hB : i ∈ B <;> simp [overwrite, flipBlock, hK, hB]

/-- Sensitive blocks of a restriction give sensitive blocks of the original function. -/
theorem hasSensitiveBlocks_of_restrict {f : Assignment n → Bool} {K : Finset (Fin n)}
    {a x : Assignment n} {m : ℕ}
    (h : HasSensitiveBlocks (fun y => f (overwrite y K a)) x m) :
    ∃ B : Fin m → Finset (Fin n), BlocksDisjoint B ∧ (∀ i, Disjoint (B i) K) ∧
      ∀ i, f (flipBlock (overwrite x K a) (B i)) ≠ f (overwrite x K a) := by
  obtain ⟨B, hB, hs⟩ := h
  refine ⟨fun i => B i \ K, fun i j hij => ?_, fun i => Finset.sdiff_disjoint, fun i => ?_⟩
  · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (hB i j hij))
  · have := hs i
    simp only [overwrite_flipBlock] at this
    exact this

/-- Restriction does not increase block sensitivity. -/
theorem restrict_blocks_le {f : Assignment n → Bool} {b : ℕ}
    (hb : ∀ x m, HasSensitiveBlocks f x m → m ≤ b) (K : Finset (Fin n)) (a : Assignment n) :
    ∀ x m, HasSensitiveBlocks (fun y => f (overwrite y K a)) x m → m ≤ b := by
  intro x m h
  obtain ⟨B, hB, -, hs⟩ := hasSensitiveBlocks_of_restrict h
  exact hb _ m ⟨B, hB, hs⟩

/-- Every sensitive-block family is bounded by `bs(f)`. -/
theorem blocks_le_bs (f : Assignment n → Bool) : ∀ x m, HasSensitiveBlocks f x m → m ≤ bs f :=
  fun _ _ h => le_bs h

/-- Overwriting is idempotent on the overwritten block. -/
theorem overwrite_overwrite (x y a : Assignment n) (K : Finset (Fin n)) :
    overwrite (overwrite x K y) K a = overwrite x K a := by
  funext i
  by_cases h : i ∈ K <;> simp [overwrite, h]

/-- Every input can be written as a flip of any other input. -/
theorem eq_flipBlock_diff (x y : Assignment n) :
    y = flipBlock x (Finset.univ.filter fun i => y i ≠ x i) := by
  funext i
  by_cases h : y i = x i
  · simp [flipBlock, h]
  · cases hx : x i <;> cases hy : y i <;> simp_all [flipBlock]

/-- Extending a disjoint block family by one more block disjoint from all others. -/
theorem blocksDisjoint_cons {m : ℕ} {B : Fin m → Finset (Fin n)} {D : Finset (Fin n)}
    (hB : BlocksDisjoint B) (hD : ∀ i, Disjoint D (B i)) :
    BlocksDisjoint (Fin.cons D B : Fin (m + 1) → Finset (Fin n)) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hD j
  | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (hD i).symm
      | succ j => simpa using hB i j (fun h => hij (by rw [h]))

end Restrictions

/-! ## Section 3: Sensitivity and certificate complexity -/

section Certificates

variable {n : ℕ}

/-- The sensitivity `s(f, x)`: the number of coordinates whose flip changes `f(x)`. -/
def sensAt (f : Assignment n → Bool) (x : Assignment n) : ℕ :=
  (Finset.univ.filter fun j => f (flipBlock x {j}) ≠ f x).card

/-- The sensitivity `s(f) = max_x s(f, x)`. -/
def sens (f : Assignment n → Bool) : ℕ := Finset.univ.sup (sensAt f)

/-- `s(f, x) ≤ s(f)`. -/
theorem sensAt_le_sens (f : Assignment n → Bool) (x : Assignment n) : sensAt f x ≤ sens f :=
  Finset.le_sup (Finset.mem_univ x)

/-- The sensitive coordinates form `s(f, x)` disjoint singleton sensitive blocks. -/
theorem hasSensitiveBlocks_sensAt (f : Assignment n → Bool) (x : Assignment n) :
    HasSensitiveBlocks f x (sensAt f x) := by
  set s := Finset.univ.filter fun j => f (flipBlock x {j}) ≠ f x
  let e := s.orderEmbOfFin rfl
  refine ⟨fun i => {e i}, blocksDisjoint_singleton e e.injective, fun i => ?_⟩
  have hmem : e i ∈ s := Finset.orderEmbOfFin_mem s rfl i
  simpa [s] using hmem

/-- `s(f) ≤ bs(f)`. -/
theorem sens_le_bs (f : Assignment n → Bool) : sens f ≤ bs f :=
  Finset.sup_le fun x _ => le_bs (hasSensitiveBlocks_sensAt f x)

/-- `U` is a certificate for `f` at `x`: every input agreeing with `x` on `U` has value `f x`. -/
def IsCertificate (f : Assignment n → Bool) (x : Assignment n) (U : Finset (Fin n)) : Prop :=
  ∀ y, (∀ i ∈ U, y i = x i) → f y = f x

/-- Every input has a certificate of size at most `c`. -/
def HasCertBound (f : Assignment n → Bool) (c : ℕ) : Prop :=
  ∀ x, ∃ U, IsCertificate f x U ∧ U.card ≤ c

/-- The full coordinate set is always a certificate. -/
theorem hasCertBound_n (f : Assignment n → Bool) : HasCertBound f n := by
  intro x
  refine ⟨Finset.univ, fun y hy => ?_, by simp⟩
  have : y = x := funext fun i => hy i (Finset.mem_univ i)
  rw [this]

/-- The certificate complexity `C(f)`: the least `c` with `HasCertBound f c`. -/
noncomputable def cert (f : Assignment n → Bool) : ℕ := by
  classical
  exact Nat.find ⟨n, hasCertBound_n f⟩

/-- `C(f)` is attained. -/
theorem hasCertBound_cert (f : Assignment n → Bool) : HasCertBound f (cert f) := by
  classical
  unfold cert
  exact Nat.find_spec ⟨n, hasCertBound_n f⟩

/-- `C(f) ≤ c` whenever every input has a certificate of size `≤ c`. -/
theorem cert_le {f : Assignment n → Bool} {c : ℕ} (h : HasCertBound f c) : cert f ≤ c := by
  classical
  unfold cert
  exact Nat.find_min' _ h

/-- Flipping one coordinate of a flipped block removes it from the block. -/
theorem flipBlock_flipBlock_singleton (x : Assignment n) {B : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ B) : flipBlock (flipBlock x B) {j} = flipBlock x (B.erase j) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [flipBlock, hj]
  · by_cases hiB : i ∈ B <;> simp [flipBlock, hij, hiB]

/-- **Minimal sensitive blocks are small:** every sensitive block `D` contains a sensitive block
of size at most `s(f)`. -/
theorem exists_small_sensitive_subblock {f : Assignment n → Bool} {x : Assignment n}
    {D : Finset (Fin n)} (hD : f (flipBlock x D) ≠ f x) :
    ∃ B ⊆ D, f (flipBlock x B) ≠ f x ∧ B.card ≤ sens f := by
  classical
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image
    (D.powerset.filter fun B => f (flipBlock x B) ≠ f x) Finset.card
    ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self D, hD⟩⟩
  obtain ⟨hBD, hBs⟩ := Finset.mem_filter.mp hBmem
  refine ⟨B, Finset.mem_powerset.mp hBD, hBs, ?_⟩
  have hsub : B ⊆ Finset.univ.filter fun j =>
      f (flipBlock (flipBlock x B) {j}) ≠ f (flipBlock x B) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [flipBlock_flipBlock_singleton x hj]
    intro heq
    have hnot : ¬ f (flipBlock x (B.erase j)) ≠ f x := by
      intro hne
      have := hBmin (B.erase j) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j B).trans
          (Finset.mem_powerset.mp hBD)), hne⟩)
      have hlt := Finset.card_erase_lt_of_mem hj
      omega
    push Not at hnot
    exact hBs (heq.symm.trans hnot)
  exact (Finset.card_le_card hsub).trans (sensAt_le_sens f _)

/-- **Certificate versus sensitivity × block sensitivity (Nisan 1991 / BBCMW Lemma 3.4).** The union
of a maximal family of disjoint small sensitive blocks at `x` is a certificate, so every input has
a certificate of size at most `s(f) · bs(f, x)`. -/
theorem exists_certificate_le_sens_mul_bsAt (f : Assignment n → Bool) (x : Assignment n) :
    ∃ U, IsCertificate f x U ∧ U.card ≤ sens f * bsAt f x := by
  classical
  let P : ℕ → Prop := fun k => ∃ B : Fin k → Finset (Fin n), BlocksDisjoint B ∧
    ∀ i, f (flipBlock x (B i)) ≠ f x ∧ (B i).card ≤ sens f
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hPle : ∀ k, P k → k ≤ n := fun k ⟨B, hB, hs⟩ =>
    HasSensitiveBlocks.le (f := f) (x := x) ⟨B, hB, fun i => (hs i).1⟩
  set m := Nat.findGreatest P n with hm
  obtain ⟨B, hB, hs⟩ : P m := Nat.findGreatest_spec (Nat.zero_le n) hP0
  have hmbs : m ≤ bsAt f x := le_bsAt ⟨B, hB, fun i => (hs i).1⟩
  refine ⟨Finset.univ.biUnion B, fun y hy => ?_, ?_⟩
  · by_contra hne
    set D := Finset.univ.filter fun i => y i ≠ x i
    have hyD : y = flipBlock x D := eq_flipBlock_diff x y
    obtain ⟨B', hB'D, hB's, hB'c⟩ := exists_small_sensitive_subblock (hyD ▸ hne)
    have hdisj : ∀ i, Disjoint B' (B i) := by
      intro i
      refine Finset.disjoint_left.mpr fun j hjB' hjB => ?_
      have hjD := hB'D hjB'
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hjD
      exact hjD (hy j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hjB⟩))
    have hPm1 : P (m + 1) := by
      refine ⟨Fin.cons B' B, blocksDisjoint_cons hB hdisj, fun i => ?_⟩
      induction i using Fin.cases with
      | zero => simpa using ⟨hB's, hB'c⟩
      | succ i => simpa using hs i
    have hle := hPle _ hPm1
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hle hPm1
  · calc (Finset.univ.biUnion B).card ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, sens f := Finset.sum_le_sum fun i _ => (hs i).2
      _ = sens f * m := by simp [mul_comm]
      _ ≤ sens f * bsAt f x := Nat.mul_le_mul_left _ hmbs

/-- `C(f) ≤ s(f) · bs(f)`. -/
theorem cert_le_sens_mul_bs (f : Assignment n → Bool) : cert f ≤ sens f * bs f := by
  refine cert_le fun x => ?_
  obtain ⟨U, hU, hc⟩ := exists_certificate_le_sens_mul_bsAt f x
  exact ⟨U, hU, hc.trans (Nat.mul_le_mul_left _ (bsAt_le_bs f x))⟩

/-- `C(f) ≤ bs(f)²`. -/
theorem cert_le_bs_sq (f : Assignment n → Bool) : cert f ≤ bs f ^ 2 :=
  (cert_le_sens_mul_bs f).trans (by rw [sq]; exact Nat.mul_le_mul_right _ (sens_le_bs f))

/-- Restriction does not increase certificate size. -/
theorem restrict_hasCertBound {f : Assignment n → Bool} {c : ℕ} (hc : HasCertBound f c)
    (K : Finset (Fin n)) (a : Assignment n) :
    HasCertBound (fun y => f (overwrite y K a)) c := by
  intro x
  obtain ⟨U, hU, hUc⟩ := hc (overwrite x K a)
  refine ⟨U, fun y hy => hU _ fun i hi => ?_, hUc⟩
  by_cases hiK : i ∈ K
  · simp [overwrite, hiK]
  · simp [overwrite, hiK, hy i hi]

end Certificates

/-! ## Section 4: `D(f) ≤ C(f) · bs(f)` -/

section CertBs

variable {n : ℕ}

/-- **The certificate algorithm (BBCMW Lemma 5.3).**  If every input has a certificate of size
`≤ c` and every `0`-input has at most `b` disjoint sensitive blocks, then `D(f) ≤ c · b`.  The tree
repeatedly queries a `1`-certificate; each round lowers the block sensitivity of every remaining
`0`-input by one. -/
theorem hasDTDepth_cert_mul_bs0 {c : ℕ} :
    ∀ (b : ℕ) (g : Assignment n → Bool), HasCertBound g c →
      (∀ x m, g x = false → HasSensitiveBlocks g x m → m ≤ b) → HasDTDepth g (c * b) := by
  intro b
  induction b with
  | zero =>
      intro g _ hb
      refine hasDTDepth_mono (hasDTDepth_const ?_) (Nat.zero_le _)
      by_cases hz : ∃ x0, g x0 = false
      · obtain ⟨x0, hx0⟩ := hz
        have hall : ∀ y, g y = g x0 := by
          intro y
          by_contra hne
          have hblk : HasSensitiveBlocks g x0 1 :=
            ⟨fun _ => Finset.univ.filter fun i => y i ≠ x0 i, fun i j hij => absurd
              (Subsingleton.elim i j) hij, fun _ => by rw [← eq_flipBlock_diff x0 y]; exact hne⟩
          have := hb x0 1 hx0 hblk
          omega
        exact fun x y => (hall x).trans (hall y).symm
      · push Not at hz
        intro x y
        have hz' : ∀ x, g x = true := fun x => by simpa using hz x
        rw [hz' x, hz' y]
  | succ b ih =>
      intro g hc hb
      by_cases hz : ∃ z, g z = true
      · obtain ⟨z, hz⟩ := hz
        obtain ⟨K, hK, hKc⟩ := hc z
        have hstep := hasDTDepth_querySet K (f := g) (d := c * b) fun a => by
          refine ih _ (restrict_hasCertBound hc K a) fun x m hx hblk => ?_
          obtain ⟨B, hB, hBK, hs⟩ := hasSensitiveBlocks_of_restrict hblk
          set x0 := overwrite x K a
          let D := K.filter fun j => x0 j ≠ z j
          have hDK : D ⊆ K := Finset.filter_subset _ _
          have hDs : g (flipBlock x0 D) ≠ g x0 := by
            have h1 : g (flipBlock x0 D) = g z := by
              refine hK _ fun i hi => ?_
              by_cases hd : x0 i ≠ z i
              · rw [flipBlock_of_mem (Finset.mem_filter.mpr ⟨hi, hd⟩)]
                cases h0 : x0 i <;> cases h1 : z i <;> simp_all
              · push Not at hd
                have hD' : i ∉ D := by
                  simp only [D, Finset.mem_filter, not_and, not_not]
                  exact fun _ => hd
                rw [flipBlock_of_not_mem hD', hd]
            rw [h1, hz]
            exact fun h => by simp_all
          have hdisj : ∀ i, Disjoint D (B i) := fun i =>
            Finset.disjoint_of_subset_left hDK (hBK i).symm
          have hblk' : HasSensitiveBlocks g x0 (m + 1) := by
            refine ⟨Fin.cons D B, blocksDisjoint_cons hB hdisj, fun i => ?_⟩
            induction i using Fin.cases with
            | zero => simpa using hDs
            | succ i => simpa using hs i
          have := hb x0 (m + 1) hx hblk'
          omega
        refine hasDTDepth_mono hstep ?_
        calc K.card + c * b ≤ c + c * b := Nat.add_le_add_right hKc _
          _ = c * (b + 1) := by ring
      · push Not at hz
        refine hasDTDepth_mono (hasDTDepth_const fun x y => ?_) (Nat.zero_le _)
        have hx := hz x
        have hy := hz y
        simp only [Bool.not_eq_true] at hx hy
        rw [hx, hy]

/-- **`D(f) ≤ C(f) · bs(f)`** (BBCMW Lemma 5.3). -/
theorem hasDTDepth_cert_mul_bs (f : Assignment n → Bool) : HasDTDepth f (cert f * bs f) :=
  hasDTDepth_cert_mul_bs0 (bs f) f (hasCertBound_cert f) fun _ _ _ h => le_bs h

/-- **`D(f) ≤ bs(f)³`**. -/
theorem hasDTDepth_bs_cube (f : Assignment n → Bool) : HasDTDepth f (bs f ^ 3) := by
  refine hasDTDepth_mono (hasDTDepth_cert_mul_bs f) ?_
  calc cert f * bs f ≤ bs f ^ 2 * bs f := Nat.mul_le_mul_right _ (cert_le_bs_sq f)
    _ = bs f ^ 3 := by ring

end CertBs

/-! ## Section 5: `D(f) ≤ bs(f) · deg(f)²` (Nisan–Smolensky) -/

section Degree

variable {n : ℕ}

/-- A Boolean function with an exact representation of degree `0` is constant. -/
theorem const_of_exactDegLe_zero {g : Assignment n → Bool} (h : ExactDegLe g 0) :
    ∀ x y, g x = g y := by
  obtain ⟨c, hc, hrep⟩ := h
  have hrep' : ∀ x, bitVal ℝ (g x) = ∑ S, c S * mono ℝ S x := hrep
  have hval : ∀ x, bitVal ℝ (g x) = c ∅ := by
    intro x
    rw [hrep' x, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [hc S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  intro x y
  have := (hval x).trans (hval y).symm
  cases hx : g x <;> cases hy : g y <;> simp_all

/-- Restricting a monomial `χ_S` by fixing the coordinates in `U` leaves degree `|S \ U|`. -/
theorem degLe_restrict_mono (S U : Finset (Fin n)) (a : Assignment n) :
    DegLe ℝ (fun x => mono ℝ S (overwrite x U a)) (S.filter fun i => i ∉ U).card := by
  classical
  have h := DegLe.prod (R := ℝ) S (p := fun i x => bitVal ℝ (overwrite x U a i))
    (d := fun i => if i ∈ U then 0 else 1) (fun i _ => by
      by_cases hi : i ∈ U
      · simp only [hi, ↓reduceIte]
        exact (degLe_const (bitVal ℝ (a i))).congr (fun x => by simp [overwrite, hi])
      · simp only [hi, ↓reduceIte]
        exact (degLe_bit i).congr (fun x => by simp [overwrite, hi]))
  refine (h.congr (fun x => rfl)).mono_deg (le_of_eq ?_)
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ U <;> simp [hi]

/-- The coordinates where an overwrite differs from the base point lie in the overwritten set. -/
theorem diff_overwrite_subset (ρ y : Assignment n) (M : Finset (Fin n)) :
    (Finset.univ.filter fun j => overwrite ρ M y j ≠ ρ j) ⊆ M := by
  intro j hj
  by_contra hjM
  simp [overwrite, hjM] at hj

/-- **Nisan–Smolensky:** if `f` has degree at most `d` and at most `b` disjoint sensitive blocks at
every input, then `D(f) ≤ b · d²`.  Each round queries the union of a maximal disjoint family of
maxonomials (at most `b` of them, each of size `d`); every maxonomial meets the queried set, so
the restricted function has degree at most `d - 1`. -/
theorem hasDTDepth_bs_mul_deg_sq {b : ℕ} :
    ∀ (d : ℕ) (g : Assignment n → Bool), ExactDegLe g d →
      (∀ x m, HasSensitiveBlocks g x m → m ≤ b) → HasDTDepth g (b * d ^ 2) := by
  intro d
  induction d with
  | zero =>
      intro g hg _
      exact hasDTDepth_mono (hasDTDepth_const (const_of_exactDegLe_zero hg)) (Nat.zero_le _)
  | succ d ih =>
      intro g hg hb
      classical
      obtain ⟨c, hc, hrep⟩ := id hg
      let ρ0 : Assignment n := fun _ => false
      let P : ℕ → Prop := fun k => ∃ M : Fin k → Finset (Fin n), BlocksDisjoint M ∧
        ∀ i, (M i).card = d + 1 ∧ c (M i) ≠ 0
      have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      have hblocks : ∀ k, P k → HasSensitiveBlocks g ρ0 k := by
        rintro k ⟨M, hM, hMc⟩
        have hex : ∀ i, ∃ y, bitVal ℝ (g (overwrite ρ0 (M i) y)) ≠ bitVal ℝ (g ρ0) := fun i =>
          exists_ne_on_subcube_of_rep (p := fun x => bitVal ℝ (g x)) hc hrep (hMc i).1 (hMc i).2
            (Finset.card_pos.mp (by rw [(hMc i).1]; omega)) ρ0
        choose y hy using hex
        refine ⟨fun i => Finset.univ.filter fun j => overwrite ρ0 (M i) (y i) j ≠ ρ0 j,
          fun i j hij => ?_, fun i => ?_⟩
        · exact Finset.disjoint_of_subset_left (diff_overwrite_subset _ _ _)
            (Finset.disjoint_of_subset_right (diff_overwrite_subset _ _ _) (hM i j hij))
        · have e := eq_flipBlock_diff ρ0 (overwrite ρ0 (M i) (y i))
          intro h
          apply hy i
          rw [e]
          beta_reduce at h
          rw [h]
      have hPle : ∀ k, P k → k ≤ n := fun k hk => (hblocks k hk).le
      set m := Nat.findGreatest P n with hm
      obtain ⟨M, hM, hMc⟩ : P m := Nat.findGreatest_spec (Nat.zero_le n) hP0
      have hmb : m ≤ b := hb _ _ (hblocks m ⟨M, hM, hMc⟩)
      set U := Finset.univ.biUnion M with hU
      have hmeet : ∀ S, S.card = d + 1 → c S ≠ 0 → ∃ j ∈ S, j ∈ U := by
        intro S hS hcS
        by_contra hcon
        push Not at hcon
        have hdisj : ∀ i, Disjoint S (M i) := fun i => Finset.disjoint_left.mpr
          fun j hjS hjM => hcon j hjS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hjM⟩)
        have hPm1 : P (m + 1) := by
          refine ⟨Fin.cons S M, blocksDisjoint_cons hM hdisj, fun i => ?_⟩
          induction i using Fin.cases with
          | zero => simpa using ⟨hS, hcS⟩
          | succ i => simpa using hMc i
        exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (hPle _ hPm1) hPm1
      have hUc : U.card ≤ b * (d + 1) := by
        calc U.card ≤ ∑ i, (M i).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin m, (d + 1) := Finset.sum_congr rfl fun i _ => (hMc i).1
          _ = m * (d + 1) := by simp
          _ ≤ b * (d + 1) := Nat.mul_le_mul_right _ hmb
      have hstep := hasDTDepth_querySet U (f := g) (d := b * d ^ 2) fun a => by
        refine ih _ ?_ (restrict_blocks_le hb U a)
        have hterm : ∀ S, DegLe ℝ (fun x => c S * mono ℝ S (overwrite x U a)) d := by
          intro S
          by_cases h0 : c S = 0
          · exact (degLe_zero_fun d).congr (fun x => by simp [h0])
          · have hSle : S.card ≤ d + 1 := by
              by_contra h
              exact h0 (hc S (by omega))
            refine ((degLe_restrict_mono S U a).const_mul (c S)).mono_deg ?_
            rcases Nat.lt_or_ge S.card (d + 1) with hlt | hge
            · exact (Finset.card_filter_le _ _).trans (by omega)
            · obtain ⟨j, hjS, hjU⟩ := hmeet S (by omega) h0
              have hlt : (S.filter fun i => i ∉ U).card < S.card :=
                Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hjS, by simpa using hjU⟩)
              omega
        exact (DegLe.sum Finset.univ fun S _ => hterm S).congr (fun x => hrep _)
      refine hasDTDepth_mono hstep ?_
      have hsq : b * (d + 1) ^ 2 = b * (d + 1) + b * d ^ 2 + b * d := by ring
      omega

end Degree

/-! ## Section 6: The BBCMW main theorem -/

section Main

variable {n : ℕ}

/-- **`D(f) ≤ bs(f) · deg(f)²`** (Nisan–Smolensky). -/
theorem hasDTDepth_bs_mul_exactDeg_sq (f : Assignment n → Bool) :
    HasDTDepth f (bs f * exactDeg f ^ 2) :=
  hasDTDepth_bs_mul_deg_sq _ f (exactDegLe_exactDeg f) (blocks_le_bs f)

/-- **`D(f) ≤ deg(f)⁴`**. -/
theorem hasDTDepth_exactDeg_four (f : Assignment n → Bool) : HasDTDepth f (exactDeg f ^ 4) := by
  refine hasDTDepth_mono (hasDTDepth_bs_mul_exactDeg_sq f) ?_
  calc bs f * exactDeg f ^ 2 ≤ exactDeg f ^ 2 * exactDeg f ^ 2 :=
        Nat.mul_le_mul_right _ (bs_le_exactDeg_sq f)
    _ = exactDeg f ^ 4 := by ring

/-- **`D(f) ≤ 125 deg_{1/3}(f)⁶`**. -/
theorem hasDTDepth_approxDeg_six (f : Assignment n → Bool) :
    HasDTDepth f (125 * approxDeg f ^ 6) := by
  refine hasDTDepth_mono (hasDTDepth_bs_cube f) ?_
  calc bs f ^ 3 ≤ (5 * approxDeg f ^ 2) ^ 3 := Nat.pow_le_pow_left (bs_le_five_approxDeg_sq f) 3
    _ = 125 * approxDeg f ^ 6 := by ring

/-- **BBCMW Main Theorem (bounded error):** for every total `f`, a `T`-query bounded-error quantum
algorithm implies a deterministic decision tree of depth `8000 T⁶`, i.e. `D(f) = O(Q_2(f)⁶)`. -/
theorem hasDTDepth_of_q2Le {f : Assignment n → Bool} {T : ℕ} (h : Q2Le f T) :
    HasDTDepth f (8000 * T ^ 6) := by
  refine hasDTDepth_mono (hasDTDepth_bs_cube f) ?_
  calc bs f ^ 3 ≤ (20 * T ^ 2) ^ 3 := Nat.pow_le_pow_left (bs_le_twenty_mul_sq_of_q2Le h) 3
    _ = 8000 * T ^ 6 := by ring

/-- **BBCMW Main Theorem (exact):** for every total `f`, a `T`-query exact quantum algorithm
implies a deterministic decision tree of depth `16 T⁴`, i.e. `D(f) = O(Q_E(f)⁴)`. -/
theorem hasDTDepth_of_qELe {f : Assignment n → Bool} {T : ℕ} (h : QELe f T) :
    HasDTDepth f (16 * T ^ 4) := by
  refine hasDTDepth_mono (hasDTDepth_exactDeg_four f) ?_
  calc exactDeg f ^ 4 ≤ (2 * T) ^ 4 := Nat.pow_le_pow_left (exactDeg_le_two_mul_of_exact h) 4
    _ = 16 * T ^ 4 := by ring

/-- `D(f) ≤ 8000 Q_2(f)⁶` in terms of the least decision-tree depth. -/
theorem detDepth_le_of_q2Le {f : Assignment n → Bool} {T : ℕ} (h : Q2Le f T) :
    detDepth f ≤ 8000 * T ^ 6 :=
  detDepth_le (hasDTDepth_of_q2Le h)

/-- `D(f) ≤ 16 Q_E(f)⁴` in terms of the least decision-tree depth. -/
theorem detDepth_le_of_qELe {f : Assignment n → Bool} {T : ℕ} (h : QELe f T) :
    detDepth f ≤ 16 * T ^ 4 :=
  detDepth_le (hasDTDepth_of_qELe h)

end Main

/-! ## Section 7: Deutsch–Jozsa — totality is necessary -/

section DeutschJozsa

variable {m : ℕ}

/-- `x` is constant. -/
def IsConstInput {n : ℕ} (x : Assignment n) : Prop := ∀ i j, x i = x j

/-- `x ∈ {0, 1}^{2m}` is balanced: exactly `m` of its bits are set. -/
def IsBalancedInput (x : Assignment (2 * m)) : Prop := weight x = m

/-- The Deutsch–Jozsa promise problem as a total search relation: answer `true` on constant
inputs and `false` on balanced inputs; inputs outside the promise accept either answer. -/
def djRel (m : ℕ) (x : Assignment (2 * m)) (b : Bool) : Prop :=
  (IsConstInput x → b = true) ∧ (IsBalancedInput x → b = false)

/-- **Deterministic lower bound for Deutsch–Jozsa:** every decision tree solving the promise
problem on `2m` bits has depth at least `m + 1`.  An adversary answers `0` to the at most `m`
queries made on the all-zero input and completes a balanced input outside them. -/
theorem dj_det_lower_bound (t : QueryDT (2 * m) Bool) (ht : dtSolvesRel t (djRel m)) :
    m + 1 ≤ dtDepth t := by
  classical
  by_contra hlt
  push Not at hlt
  let z : Assignment (2 * m) := fun _ => false
  have hQ : (queried t z).card ≤ m := (card_queried_le t z).trans (by omega)
  have hQc : m ≤ (queried t z)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨W, hWsub, hWc⟩ := Finset.exists_subset_card_eq hQc
  let y : Assignment (2 * m) := fun i => decide (i ∈ W)
  have hagree : ∀ i ∈ queried t z, y i = z i := by
    intro i hi
    have hiW : i ∉ W := fun h => Finset.mem_compl.mp (hWsub h) hi
    simp [y, z, hiW]
  have heq := eval_eq_of_agree t z y hagree
  have hz : t.eval z = true := (ht z).1 (fun _ _ => rfl)
  have hyb : IsBalancedInput y := by
    show weight y = m
    unfold weight
    simpa [y, Finset.filter_mem_eq_inter] using hWc
  have hy : t.eval y = false := (ht y).2 hyb
  rw [heq, hz] at hy
  exact Bool.noConfusion hy

/-- **Deterministic upper bound for Deutsch–Jozsa:** querying `m + 1` bits suffices. -/
theorem dj_det_upper_bound (hm : 1 ≤ m) : HasRelDTDepth (djRel m) (m + 1) := by
  classical
  let K : Finset (Fin (2 * m)) := Finset.univ.filter fun i => i.val < m + 1
  have hK : K.card = m + 1 := by
    simp only [K, Fin.card_filter_val_lt]
    omega
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  have hi0K : i0 ∈ K := by simp [K, i0]
  let g : Assignment (2 * m) → Bool := fun x => decide (∀ i ∈ K, x i = x i0)
  have hg : HasDTDepth g (m + 1) := by
    have h := hasDTDepth_querySet K (f := g) (d := 0) fun a => hasDTDepth_const fun x y => by
      have hx : ∀ w : Assignment (2 * m), g (overwrite w K a) = decide (∀ i ∈ K, a i = a i0) :=
        fun w => decide_eq_decide.mpr ⟨fun h i hi => by simpa [overwrite, hi, hi0K] using h i hi,
          fun h i hi => by simpa [overwrite, hi, hi0K] using h i hi⟩
      rw [hx x, hx y]
    simpa [hK] using h
  obtain ⟨t, htd, htc⟩ := hg
  refine ⟨t, htd, fun x => ?_⟩
  show djRel m x (t.eval x)
  rw [htc x]
  refine ⟨fun hc => decide_eq_true fun i _ => hc i i0, fun hb => decide_eq_false fun hall => ?_⟩
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have hw : (Finset.univ.filter fun i => x i = true).card = m := hb
  cases hv : x i0
  · have hsub : K ⊆ Finset.univ.filter fun i => ¬ x i = true := by
      intro i hi
      simp [hall i hi, hv]
    have := Finset.card_le_card hsub
    omega
  · have hsub : K ⊆ Finset.univ.filter fun i => x i = true := by
      intro i hi
      simp [hall i hi, hv]
    have := Finset.card_le_card hsub
    omega

/-! ### The one-query exact quantum algorithm -/

section Householder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Householder reflection `H = I - (2/c) v vᵀ` (with `c = ‖v‖²`) as a complex matrix. -/
noncomputable def householder (v : ι → ℝ) (c : ℝ) : Matrix ι ι ℂ :=
  fun i j => (((if i = j then 1 else 0) - 2 / c * v i * v j : ℝ) : ℂ)

/-- The real identity `(I - (2/c) v vᵀ)² = I` when `c = ‖v‖² ≠ 0`. -/
theorem householder_sum_real (v : ι → ℝ) {c : ℝ} (hc : ∑ k, v k ^ 2 = c) (hc0 : c ≠ 0)
    (i j : ι) :
    ∑ k, ((if i = k then (1 : ℝ) else 0) - 2 / c * v i * v k) *
      ((if k = j then 1 else 0) - 2 / c * v k * v j) = if i = j then 1 else 0 := by
  have e : ∀ k, ((if i = k then (1 : ℝ) else 0) - 2 / c * v i * v k) *
      ((if k = j then 1 else 0) - 2 / c * v k * v j) =
      (if i = k then (if k = j then 1 else 0) else 0) - (if i = k then 2 / c * v k * v j else 0) -
        (if k = j then 2 / c * v i * v k else 0) + (2 / c) ^ 2 * v i * v j * v k ^ 2 := by
    intro k
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hc]
  have h4 : (2 / c) ^ 2 * v i * v j * c = 2 * (2 / c * v i * v j) := by
    field_simp
  rw [h4]
  ring

/-- `H² = I`. -/
theorem householder_mul_self (v : ι → ℝ) {c : ℝ} (hc : ∑ k, v k ^ 2 = c) (hc0 : c ≠ 0) :
    householder v c * householder v c = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [householder]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, householder_sum_real v hc hc0 i j]
  split_ifs <;> simp

/-- `H` is symmetric. -/
theorem householder_symm (v : ι → ℝ) (c : ℝ) (i j : ι) :
    householder v c i j = householder v c j i := by
  simp only [householder]
  congr 1
  by_cases h : i = j
  · subst h
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

/-- `H` is self-adjoint. -/
theorem star_householder (v : ι → ℝ) (c : ℝ) : star (householder v c) = householder v c := by
  ext i j
  rw [Matrix.star_apply, householder_symm]
  simp [householder, Complex.conj_ofReal]

/-- `H` is unitary. -/
theorem householder_unitary (v : ι → ℝ) {c : ℝ} (hc : ∑ k, v k ^ 2 = c) (hc0 : c ≠ 0) :
    householder v c ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_householder, householder_mul_self v hc hc0]

end Householder

/-- The uniform amplitude `1/√(2m)`. -/
noncomputable def djAmp (m : ℕ) : ℝ := 1 / Real.sqrt (2 * m)

/-- The initial basis state `|0⟩` of the Deutsch–Jozsa algorithm. -/
def djInit (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m) := ⟨0, by omega⟩

/-- The reflection vector `v = |0⟩ - |u⟩`, where `|u⟩` is the uniform superposition. -/
noncomputable def djVec (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m) → ℝ :=
  fun k => (if k = djInit m hm then 1 else 0) - djAmp m

/-- `‖v‖² = 2 - 2/√(2m)`. -/
noncomputable def djNorm (m : ℕ) : ℝ := 2 - 2 * djAmp m

/-- The uniform amplitude squared is `1/(2m)`. -/
theorem djAmp_sq (hm : 1 ≤ m) : djAmp m ^ 2 = 1 / (2 * m) := by
  have hpos : (0 : ℝ) ≤ 2 * m := by positivity
  rw [djAmp, div_pow, Real.sq_sqrt hpos, one_pow]

/-- The uniform amplitude is strictly below `1` (as `2m ≥ 2`). -/
theorem djAmp_lt_one (hm : 1 ≤ m) : djAmp m < 1 := by
  have h2 : (1 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hs : 1 < Real.sqrt (2 * m) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  rw [djAmp, div_lt_one (by linarith)]
  exact hs

/-- `‖v‖² = djNorm m`. -/
theorem djVec_sum (hm : 1 ≤ m) : ∑ k, djVec m hm k ^ 2 = djNorm m := by
  have e : ∀ k, djVec m hm k ^ 2 =
      (if k = djInit m hm then 1 - 2 * djAmp m else 0) + djAmp m ^ 2 := by
    intro k
    by_cases h : k = djInit m hm <;> simp only [djVec, h, ↓reduceIte] <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, djAmp_sq hm]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [djNorm]
  push_cast
  field_simp
  ring

/-- `‖v‖² ≠ 0`. -/
theorem djNorm_ne_zero (hm : 1 ≤ m) : djNorm m ≠ 0 := by
  have := djAmp_lt_one hm
  rw [djNorm]
  linarith

/-- The first column of the Householder matrix is the uniform superposition. -/
theorem dj_householder_col (hm : 1 ≤ m) (k : Fin (2 * m)) :
    householder (djVec m hm) (djNorm m) k (djInit m hm) = (djAmp m : ℂ) := by
  simp only [householder]
  congr 1
  have hlt := djAmp_lt_one hm
  have h1 : 2 / djNorm m * djVec m hm (djInit m hm) = 1 := by
    simp only [djVec, djNorm, ↓reduceIte]
    have h1u : 1 - djAmp m ≠ 0 := by linarith
    field_simp
  calc (if k = djInit m hm then 1 else 0) - 2 / djNorm m * djVec m hm k * djVec m hm (djInit m hm)
      = (if k = djInit m hm then 1 else 0) -
          djVec m hm k * (2 / djNorm m * djVec m hm (djInit m hm)) := by ring
    _ = djAmp m := by
        rw [h1, mul_one]
        simp [djVec]

/-- **The Deutsch–Jozsa algorithm** on `2m` bits: apply the Householder reflection `H` (which maps
`|0⟩` to the uniform superposition), one phase-oracle query, and `H` again; then measure `|0⟩`. -/
noncomputable def djAlgorithm (m : ℕ) (hm : 1 ≤ m) : QueryAlgorithm (2 * m) (Fin (2 * m)) where
  T := 1
  U := fun _ => householder (djVec m hm) (djNorm m)
  U_unitary := fun _ => householder_unitary _ (djVec_sum hm) (djNorm_ne_zero hm)
  oracle := phaseOracle some
  oracle_unitary := phaseOracle_unitary some
  oracle_degLe := phaseOracle_degLe some
  init := djInit m hm

/-- The final amplitude of `|0⟩` is the average phase `(1/2m) ∑_k (-1)^{x_k}`. -/
theorem dj_amplitude (hm : 1 ≤ m) (x : Assignment (2 * m)) :
    (djAlgorithm m hm).state x 1 (djInit m hm) =
      ((1 / (2 * m) * ∑ k, (if x k then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
  have h0 : ∀ k, (djAlgorithm m hm).state x 0 k = (djAmp m : ℂ) := by
    intro k
    simp only [QueryAlgorithm.state, djAlgorithm]
    rw [← dj_householder_col hm k]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs0 : (djAlgorithm m hm).state x 0 = fun _ => (djAmp m : ℂ) := funext h0
  have hO : ∀ j, ((phaseOracle some x).mulVec (fun _ => (djAmp m : ℂ))) j =
      phaseSign some x j * djAmp m := fun j => Matrix.mulVec_diagonal _ _ j
  show ∑ j, householder (djVec m hm) (djNorm m) (djInit m hm) j *
      ((phaseOracle some x).mulVec ((djAlgorithm m hm).state x 0)) j = _
  rw [hs0]
  simp only [hO]
  have hsym : ∀ k, householder (djVec m hm) (djNorm m) (djInit m hm) k = (djAmp m : ℂ) :=
    fun k => by rw [householder_symm, dj_householder_col]
  simp only [hsym]
  rw [← djAmp_sq hm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hk : x k <;> simp [phaseSign, hk] <;> ring

/-- The sum of phases `∑_k (-1)^{x_k}` equals `2m - 2|x|`. -/
theorem sum_phase_eq (x : Assignment (2 * m)) :
    ∑ k, (if x k then (-1 : ℝ) else 1) = 2 * m - 2 * weight x := by
  classical
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  unfold weight
  have hc : ((Finset.univ.filter fun i => ¬ x i = true).card : ℝ) =
      2 * m - (Finset.univ.filter fun i => x i = true).card := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : (Finset.univ.filter fun i => ¬ x i = true).card +
      (Finset.univ.filter fun i => x i = true).card = 2 * m)
  simp only [Bool.not_eq_true] at hc ⊢
  rw [hc]
  ring

/-- **Deutsch–Jozsa with one exact query:** the algorithm makes one query, accepts every constant
input with probability `1`, and accepts every balanced input with probability `0`. -/
theorem deutschJozsa_exact_one_query (hm : 1 ≤ m) :
    (djAlgorithm m hm).T = 1 ∧ ∀ x : Assignment (2 * m),
      (IsConstInput x → (djAlgorithm m hm).prob x {djInit m hm} = 1) ∧
      (IsBalancedInput x → (djAlgorithm m hm).prob x {djInit m hm} = 0) := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨rfl, fun x => ⟨fun hc => ?_, fun hb => ?_⟩⟩
  · have hT : (djAlgorithm m hm).T = 1 := rfl
    rw [QueryAlgorithm.prob, Finset.sum_singleton, hT, dj_amplitude, Complex.normSq_ofReal,
      sum_phase_eq]
    have hw : weight x = 0 ∨ weight x = 2 * m := by
      cases hv : x (djInit m hm)
      · left
        unfold weight
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        rw [hc i (djInit m hm), hv]
        decide
      · right
        unfold weight
        rw [Finset.filter_true_of_mem fun i _ => (hc i (djInit m hm)).trans hv,
          Finset.card_univ, Fintype.card_fin]
    rcases hw with hw | hw <;> rw [hw] <;> push_cast <;> field_simp <;> ring
  · have hT : (djAlgorithm m hm).T = 1 := rfl
    rw [QueryAlgorithm.prob, Finset.sum_singleton, hT, dj_amplitude, Complex.normSq_ofReal,
      sum_phase_eq]
    have hw : weight x = m := hb
    rw [hw]
    ring

/-- **Exponential separation for partial functions:** on the Deutsch–Jozsa promise over `2m`
bits, one exact quantum query suffices while deterministic decision trees need exactly `m + 1`
queries.  Hence the polynomial relation `D(f) ≤ 8000 Q_2(f)⁶` requires totality. -/
theorem dj_separation (hm : 1 ≤ m) :
    (djAlgorithm m hm).T = 1 ∧
      (∀ x : Assignment (2 * m),
        (IsConstInput x → (djAlgorithm m hm).prob x {djInit m hm} = 1) ∧
        (IsBalancedInput x → (djAlgorithm m hm).prob x {djInit m hm} = 0)) ∧
      HasRelDTDepth (djRel m) (m + 1) ∧
      ∀ t : QueryDT (2 * m) Bool, dtSolvesRel t (djRel m) → m + 1 ≤ dtDepth t :=
  ⟨(deutschJozsa_exact_one_query hm).1, (deutschJozsa_exact_one_query hm).2,
    dj_det_upper_bound hm, fun t ht => dj_det_lower_bound t ht⟩

end DeutschJozsa

end PNP.BBCMWQuantumVsDetQueryTheorem
