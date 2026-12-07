/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SBISmallRestrictionCore

/-!
# The Switching Lemma for Small Restrictions

This module proves the switching lemma for small restrictions of Segerlind, Buss, and
Impagliazzo (*SIAM J. Comput.* 33(5):1171–1200, 2004, `doi:10.1137/S0097539703428555`) for every
regular restriction space, by exact finite counting, and compiles its consequences for `k`-DNF
Resolution `Res(k)`.

## Main results

1. **Section 1 (assignments on a variable list):** `allAssignsOn V` lists all `2 ^ |V|` partial
   restrictions fixing exactly the variables of `V`.
2. **Section 2 (decision trees from local trees):** `exists_tree_of_local` builds a decision tree
   that first queries the variables of `V` and then switches to a tree that is valid for each
   assignment of `V`.
3. **Section 3 (switching lemma):** `sbi_switching_lemma`: for a restriction space that is regular
   for width-`k` terms with ratio `num / den`, and any `c` with `num ^ c * 2 ≤ den ^ c`, every
   `k`-DNF `φ` and every `s` satisfy
   `2 ^ s * cnt (fun i => sbiFail φ (sbiHeight c k s) (R i)) ≤ Fintype.card ι`, i.e. outside a
   `2 ^ (-s)` fraction of the space, `φ` restricted by `R i` is computed by a decision tree of
   height at most `sbiHeight c k s`. The proof is the induction on `k` of the paper: a large greedy
   packing of disjoint terms is killed by the covering-number lemma, and a small packing yields a
   small cover whose assignments reduce the width by one. `sbiHeight_lt` gives the explicit bound
   `sbiHeight c k s < (1 + k * c) ^ k * (s + 1)`.
4. **Section 4 (compilation for `Res(k)`):** `sbi_exists_good_restriction` (union bound over many
   DNFs, avoiding an extra bad event), `sbi_resK_to_shallow_dt_refutation` (every line of a
   `Res(k)` refutation is represented by a shallow decision tree under a single good restriction),
   and `sbi_resK_to_narrow_dagRes` (the restricted CNF then has a DAG-like Resolution refutation of
   width at most `max (cnfWidth (applyResCNF ρ cnf)) (3 * sbiHeight c k s)`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace PNP.SBISmallRestrictionSwitchingLemma

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.SBISmallRestrictionCore

/-! ## Section 1: All Assignments to a Variable List -/

/-- All partial restrictions that fix exactly the variables of `V` (as functions; `2 ^ |V|` list
entries, counted with multiplicity when `V` repeats variables). -/
def allAssignsOn {n : Nat} : List (Fin n) → List (PartialRes n)
  | [] => [fun _ => none]
  | v :: vs => (allAssignsOn vs).flatMap fun σ => [setRes σ v false, setRes σ v true]

private theorem length_flatMap_pair {α β : Type} (f g : α → β) :
    ∀ L : List α, (L.flatMap fun x => [f x, g x]).length = 2 * L.length
  | [] => rfl
  | x :: xs => by
      rw [List.flatMap_cons, List.length_append, length_flatMap_pair f g xs]
      simp only [List.length_cons, List.length_nil]
      omega

/-- There are `2 ^ |V|` entries in `allAssignsOn V`. -/
theorem length_allAssignsOn {n : Nat} : ∀ V : List (Fin n), (allAssignsOn V).length = 2 ^ V.length
  | [] => rfl
  | v :: vs => by
      rw [allAssignsOn, length_flatMap_pair, length_allAssignsOn vs, List.length_cons, pow_succ]
      ring

/-- Every entry of `allAssignsOn V` fixes the variables of `V` and leaves all others free. -/
theorem mem_allAssignsOn {n : Nat} :
    ∀ (V : List (Fin n)) {α : PartialRes n}, α ∈ allAssignsOn V →
      ∀ v, (v ∈ V → α v ≠ none) ∧ (v ∉ V → α v = none)
  | [], α, hα, v => by
      obtain rfl := List.mem_singleton.mp hα
      exact ⟨fun h => (nomatch h), fun _ => rfl⟩
  | u :: us, α, hα, v => by
      obtain ⟨σ, hσ, hmem⟩ := List.mem_flatMap.mp hα
      have ih := mem_allAssignsOn us hσ v
      have hset : ∃ b, α = setRes σ u b := by
        rcases List.mem_cons.mp hmem with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, List.mem_singleton.mp h⟩
      obtain ⟨b, rfl⟩ := hset
      by_cases hvu : v = u
      · subst hvu
        exact ⟨fun _ => by simp [setRes], fun h => absurd List.mem_cons_self h⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · have hv : v ∈ us := (List.mem_cons.mp h).resolve_left hvu
          simp only [setRes, hvu, ↓reduceIte]
          exact ih.1 hv
        · have hv : v ∉ us := fun h' => h (List.mem_cons_of_mem _ h')
          simp only [setRes, hvu, ↓reduceIte]
          exact ih.2 hv

/-- For every total assignment `f`, some entry of `allAssignsOn V` agrees with `f` on `V`. -/
theorem exists_mem_allAssignsOn {n : Nat} (f : Assignment n) :
    ∀ V : List (Fin n), ∃ α ∈ allAssignsOn V, ∀ v ∈ V, α v = some (f v)
  | [] => ⟨fun _ => none, List.mem_singleton_self _, fun v hv => by cases hv⟩
  | u :: us => by
      obtain ⟨σ, hσ, hagree⟩ := exists_mem_allAssignsOn f us
      refine ⟨setRes σ u (f u), List.mem_flatMap.mpr ⟨σ, hσ, ?_⟩, fun v hv => ?_⟩
      · cases f u
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
      · by_cases hvu : v = u
        · subst hvu; simp [setRes]
        · simp only [setRes, hvu, ↓reduceIte]
          exact hagree v ((List.mem_cons.mp hv).resolve_left hvu)

/-! ## Section 2: Decision Trees from Local Trees -/

/-- **Query-then-switch tree construction.** If for every assignment `f` of the variables of `V`
some tree of height at most `H` computes `G` on all assignments (satisfying side condition `C`)
that agree with `f` on `V`, then a single tree of height at most `|V| + H` computes `G` on all
assignments satisfying `C`. -/
theorem exists_tree_of_local {n : Nat} (G : Assignment n → Bool) (H : Nat) :
    ∀ (V : List (Fin n)) (C : Assignment n → Prop),
      (∀ f : Assignment n, ∃ T : ResKDT n, T.height ≤ H ∧
        ∀ a, C a → (∀ v ∈ V, a v = f v) → T.eval a = G a) →
      ∃ T : ResKDT n, T.height ≤ V.length + H ∧ ∀ a, C a → T.eval a = G a
  | [], C, h => by
      obtain ⟨T, hT, he⟩ := h fun _ => false
      exact ⟨T, by simpa using hT, fun a ha => he a ha fun v hv => by cases hv⟩
  | v :: vs, C, h => by
      have hb : ∀ b : Bool, ∃ T : ResKDT n, T.height ≤ vs.length + H ∧
          ∀ a, (C a ∧ a v = b) → T.eval a = G a := fun b =>
        exists_tree_of_local G H vs (fun a => C a ∧ a v = b) fun f => by
          obtain ⟨T, hT, he⟩ := h fun u => if u = v then b else f u
          refine ⟨T, hT, fun a ⟨hCa, hav⟩ hvs => he a hCa fun u hu => ?_⟩
          by_cases huv : u = v
          · subst huv; simp [hav]
          · simp only [huv, ↓reduceIte]
            exact hvs u ((List.mem_cons.mp hu).resolve_left huv)
      obtain ⟨T0, h0, e0⟩ := hb false
      obtain ⟨T1, h1, e1⟩ := hb true
      refine ⟨.branch v T0 T1, ?_, fun a ha => ?_⟩
      · simp only [ResKDT.height, List.length_cons]
        omega
      · simp only [ResKDT.eval]
        cases hav : a v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact e0 a ⟨ha, hav⟩
        · simp only [↓reduceIte]
          exact e1 a ⟨ha, hav⟩

/-! ## Section 3: The Switching Lemma -/

/-- Restricting by `α` and then by `ρ` agrees with restricting by `ρ` alone, whenever `α` only
fixes variables to their values under the patched assignment. -/
theorem applyResDNF_comp_eval {n : Nat} (ρ α : PartialRes n) (ψ : ResKDNF n) (a : Assignment n)
    (hα : ∀ v, α v = none ∨ α v = some (patchAssign ρ a v)) :
    (applyResDNF ρ (applyResDNF α ψ)).eval a = (applyResDNF ρ ψ).eval a := by
  rw [applyResDNF_eval, applyResDNF_eval, applyResDNF_eval]
  congr 1
  funext v
  dsimp only [patchAssign]
  rcases hα v with h | h
  · rw [h]; rfl
  · rw [h]; rfl

/-- Fixing a cover of all nonempty terms reduces the width of a DNF by one. -/
theorem isKDNF_applyRes_cover {n j : Nat} {φ : ResKDNF n} (hφ : isKDNF (j + 1) φ = true)
    {V : List (Fin n)} (hcov : ∀ t ∈ φ, t ≠ [] → ∃ l ∈ t, l.var ∈ V) {α : PartialRes n}
    (hα : ∀ v ∈ V, α v ≠ none) : isKDNF j (applyResDNF α φ) = true := by
  refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
  obtain ⟨t, ht, hmap⟩ := List.mem_filterMap.mp ht'
  have htlen := isKDNF_eq_true_iff.mp hφ t ht
  dsimp only [applyResTerm] at hmap
  split_ifs at hmap with hk
  injection hmap with heq
  subst heq
  by_cases hne : t = []
  · subst hne; simp
  · obtain ⟨l, hl, hlV⟩ := hcov t ht hne
    have hnk : litKilledBy α l = false := by
      cases h : litKilledBy α l with
      | false => rfl
      | true => exact absurd (List.any_eq_true.mpr ⟨l, hl, h⟩) hk
    have hsat : litSatBy α l = true := by
      have hα' := hα l.var hlV
      unfold litKilledBy at hnk
      unfold litSatBy
      cases hv : α l.var with
      | none => exact absurd hv hα'
      | some b =>
          rw [hv] at hnk
          cases b <;> cases hs : l.sign <;> simp_all
    have hlt : (t.filter fun x => !(litSatBy α x)).length < t.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨l, hl, by simp [hsat]⟩
    omega

/-- A `0`-DNF has constant semantics. -/
theorem eval_const_of_isKDNF_zero {n : Nat} {φ : ResKDNF n} (hφ : isKDNF 0 φ = true)
    (a b : Assignment n) : φ.eval a = φ.eval b := by
  have hnil : ∀ t ∈ φ, t = [] := fun t ht =>
    List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (isKDNF_eq_true_iff.mp hφ t ht))
  cases φ with
  | nil => rfl
  | cons t ts =>
      have ht : t = [] := hnil t List.mem_cons_self
      subst ht
      simp [ResKDNF.eval]

/-- Height bound of the switching lemma: at level `j + 1` with target exponent `e`, use packing
threshold `m = c * (e + 1)`, spend at most `(j + 1) * m` queries on a cover, and recurse with
exponent `e + (j + 1) * m`. -/
def sbiHeight (c : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, e => (j + 1) * (c * (e + 1)) + sbiHeight c j (e + (j + 1) * (c * (e + 1)))

private theorem mul_sum_le_of_forall {α : Type} (x Y : Nat) (g : α → Nat) :
    ∀ A : List α, (∀ a ∈ A, x * g a ≤ Y) → x * (A.map g).sum ≤ A.length * Y
  | [], _ => by simp
  | a :: A, h => by
      have ih := mul_sum_le_of_forall x Y g A fun b hb => h b (List.mem_cons_of_mem _ hb)
      have ha := h a List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
      omega

/-- Core induction of the switching lemma, at every width `j ≤ k`. -/
theorem sbi_switching_core {n k num den c : Nat} {ι : Type} [Fintype ι] {R : ι → PartialRes n}
    (hreg : SBIRegular R k num den) (hc : num ^ c * 2 ≤ den ^ c) :
    ∀ j, j ≤ k → ∀ φ : ResKDNF n, isKDNF j φ = true → ∀ e : Nat,
      2 ^ e * cnt (fun i => sbiFail φ (sbiHeight c j e) (R i)) ≤ Fintype.card ι
  | 0, _, φ, hφ, e => by
      have hnone : ∀ i, ¬ sbiFail φ (sbiHeight c 0 e) (R i) := by
        intro i hfail
        apply hfail
        refine ⟨.leaf (φ.eval fun _ => false), Nat.zero_le _, fun a => ?_⟩
        rw [applyResDNF_eval]
        exact eval_const_of_isKDNF_zero hφ _ _
      have h0 : cnt (fun i => sbiFail φ (sbiHeight c 0 e) (R i)) = 0 := by
        have := cnt_mono (P := fun i => sbiFail φ (sbiHeight c 0 e) (R i))
          (Q := fun _ => False) fun i hi => hnone i hi
        rw [cnt_false] at this
        omega
      rw [h0, Nat.mul_zero]
      exact Nat.zero_le _
  | j + 1, hjk, φ, hφ, e => by
      let φc := consistentPart φ
      let G := greedyDisjoint φc
      let m := c * (e + 1)
      have hden : 0 < den ^ m := Nat.pow_pos hreg.den_pos
      by_cases hm : m ≤ G.length
      · -- A large packing: the covering-number lemma kills the DNF.
        have hcov := sbi_covering_number_lemma hreg φ (isKDNF_mono hjk hφ) m hm
          (sbiHeight c (j + 1) e)
        have hpow : num ^ m * 2 ^ (e + 1) ≤ den ^ m := by
          calc num ^ m * 2 ^ (e + 1) = (num ^ c * 2) ^ (e + 1) := by
                dsimp only [m]; rw [pow_mul, mul_pow]
            _ ≤ (den ^ c) ^ (e + 1) := Nat.pow_le_pow_left hc _
            _ = den ^ m := by dsimp only [m]; rw [pow_mul]
        set X := cnt (fun i => sbiFail φ (sbiHeight c (j + 1) e) (R i))
        have h1 : (2 ^ (e + 1) * X) * den ^ m ≤ Fintype.card ι * den ^ m :=
          calc (2 ^ (e + 1) * X) * den ^ m = 2 ^ (e + 1) * (X * den ^ m) := by ring
            _ ≤ 2 ^ (e + 1) * (num ^ m * Fintype.card ι) := Nat.mul_le_mul_left _ hcov
            _ = (num ^ m * 2 ^ (e + 1)) * Fintype.card ι := by ring
            _ ≤ den ^ m * Fintype.card ι := Nat.mul_le_mul_right _ hpow
            _ = Fintype.card ι * den ^ m := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hden
        have h3 : 2 ^ e * X ≤ 2 ^ (e + 1) * X :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ e))
        omega
      · -- A small packing: its variables cover every term; recurse on each assignment.
        have hlt : G.length < m := Nat.lt_of_not_le hm
        let V := termVarList G
        have hφc : isKDNF (j + 1) φc = true := isKDNF_consistentPart hφ
        obtain ⟨hVlen, hVcov⟩ := sbi_small_cover φc hφc
        have hVm : V.length ≤ (j + 1) * m :=
          Nat.le_trans hVlen (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
        let A := allAssignsOn V
        let e' := e + (j + 1) * m
        let H' := sbiHeight c j e'
        have hψ : ∀ α ∈ A, isKDNF j (applyResDNF α φc) = true := fun α hα =>
          isKDNF_applyRes_cover hφc
            (fun t ht hne => hVcov t ht (mem_consistentPart.mp ht).2 hne)
            fun v hv => ((mem_allAssignsOn V hα) v).1 hv
        have hIH : ∀ α ∈ A,
            2 ^ e' * cnt (fun i => sbiFail (applyResDNF α φc) H' (R i)) ≤ Fintype.card ι :=
          fun α hα => sbi_switching_core hreg hc j (Nat.le_of_succ_le hjk) _ (hψ α hα) e'
        have hheight : V.length + H' ≤ sbiHeight c (j + 1) e := by
          show V.length + sbiHeight c j (e + (j + 1) * m) ≤
            (j + 1) * (c * (e + 1)) + sbiHeight c j (e + (j + 1) * (c * (e + 1)))
          dsimp only [m] at hVm ⊢
          omega
        have himp : ∀ i, sbiFail φ (sbiHeight c (j + 1) e) (R i) →
            ∃ α ∈ A, sbiFail (applyResDNF α φc) H' (R i) := by
          intro i hfail
          by_contra hno
          apply hfail
          refine (RepresentableBy.mono hheight ?_)
          refine representableBy_consistentPart.mp ?_
          obtain ⟨T, hT, he⟩ := exists_tree_of_local (applyResDNF (R i) φc).eval H' V
            (fun _ => True) fun f => by
              let g : Assignment n := patchAssign (R i) f
              obtain ⟨α, hαA, hαg⟩ := exists_mem_allAssignsOn g V
              have hrep : RepresentableBy (applyResDNF α φc) (R i) H' := by
                by_contra hnr
                exact hno ⟨α, hαA, hnr⟩
              obtain ⟨T, hT, he⟩ := hrep
              refine ⟨T, hT, fun a _ hav => ?_⟩
              rw [he a]
              refine applyResDNF_comp_eval (R i) α φc a fun v => ?_
              by_cases hv : v ∈ V
              · right
                rw [hαg v hv]
                dsimp only [g, patchAssign]
                rw [hav v hv]
              · left
                exact ((mem_allAssignsOn V hαA) v).2 hv
          exact ⟨T, hT, fun a => he a trivial⟩
        set X := cnt (fun i => sbiFail φ (sbiHeight c (j + 1) e) (R i))
        have hX : X ≤ (A.map fun α => cnt (fun i => sbiFail (applyResDNF α φc) H' (R i))).sum :=
          Nat.le_trans (cnt_mono himp)
            (cnt_exists_le_sum (fun α i => sbiFail (applyResDNF α φc) H' (R i)) A)
        have hsum := mul_sum_le_of_forall (2 ^ e') (Fintype.card ι)
          (fun α => cnt (fun i => sbiFail (applyResDNF α φc) H' (R i))) A hIH
        rw [length_allAssignsOn] at hsum
        have hpe : 2 ^ e * 2 ^ V.length ≤ 2 ^ e' := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by dsimp only [e']; omega)
        have hfinal : (2 ^ e * X) * 2 ^ V.length ≤ Fintype.card ι * 2 ^ V.length :=
          calc (2 ^ e * X) * 2 ^ V.length = (2 ^ e * 2 ^ V.length) * X := by ring
            _ ≤ 2 ^ e' * X := Nat.mul_le_mul_right _ hpe
            _ ≤ 2 ^ e' * (A.map fun α =>
                cnt (fun i => sbiFail (applyResDNF α φc) H' (R i))).sum :=
                Nat.mul_le_mul_left _ hX
            _ ≤ 2 ^ V.length * Fintype.card ι := hsum
            _ = Fintype.card ι * 2 ^ V.length := by ring
        exact Nat.le_of_mul_le_mul_right hfinal (Nat.pow_pos (by decide))

/-- **Segerlind–Buss–Impagliazzo switching lemma for small restrictions (exact counting form).**
Let `R : ι → PartialRes n` be a restriction space that is regular for width-`k` terms with ratio
`num / den` (`SBIRegular R k num den`), and let `c` satisfy `num ^ c * 2 ≤ den ^ c` (so
`(num / den) ^ c ≤ 1 / 2`). Then for every `k`-DNF `φ` and every `s`, outside a `2 ^ (-s)`
fraction of the space the restricted DNF `applyResDNF (R i) φ` is computed by a decision tree of
height at most `sbiHeight c k s`. -/
theorem sbi_switching_lemma {n k num den c : Nat} {ι : Type} [Fintype ι] {R : ι → PartialRes n}
    (hreg : SBIRegular R k num den) (hc : num ^ c * 2 ≤ den ^ c) (φ : ResKDNF n)
    (hφ : isKDNF k φ = true) (s : Nat) :
    2 ^ s * cnt (fun i => sbiFail φ (sbiHeight c k s) (R i)) ≤ Fintype.card ι :=
  sbi_switching_core hreg hc k (Nat.le_refl k) φ hφ s

/-- **Explicit height.** `sbiHeight c j e + e + 1 ≤ (1 + j * c) ^ j * (e + 1)`. -/
theorem sbiHeight_add_le (c : Nat) :
    ∀ j e : Nat, sbiHeight c j e + e + 1 ≤ (1 + j * c) ^ j * (e + 1)
  | 0, e => by simp [sbiHeight]
  | j + 1, e => by
      have ih := sbiHeight_add_le c j (e + (j + 1) * (c * (e + 1)))
      have hmono : (1 + j * c) ^ j ≤ (1 + (j + 1) * c) ^ j :=
        Nat.pow_le_pow_left (by nlinarith) j
      have hfac : e + (j + 1) * (c * (e + 1)) + 1 = (e + 1) * (1 + (j + 1) * c) := by ring
      calc sbiHeight c (j + 1) e + e + 1
          = sbiHeight c j (e + (j + 1) * (c * (e + 1))) + (e + (j + 1) * (c * (e + 1))) + 1 := by
            simp only [sbiHeight]; ring
        _ ≤ (1 + j * c) ^ j * (e + (j + 1) * (c * (e + 1)) + 1) := ih
        _ ≤ (1 + (j + 1) * c) ^ j * ((e + 1) * (1 + (j + 1) * c)) := by
            rw [hfac]; exact Nat.mul_le_mul_right _ hmono
        _ = (1 + (j + 1) * c) ^ (j + 1) * (e + 1) := by ring

/-- **Explicit height (strict form).** `sbiHeight c k s < (1 + k * c) ^ k * (s + 1)`. -/
theorem sbiHeight_lt (c k s : Nat) : sbiHeight c k s < (1 + k * c) ^ k * (s + 1) := by
  have := sbiHeight_add_le c k s
  omega

/-- Bernoulli-type inequality `y ^ j * (y + j) ≤ (y + 1) ^ j * y`, i.e.
`(1 + 1 / y) ^ j ≥ 1 + j / y`. -/
theorem pow_mul_add_le (y : Nat) : ∀ j : Nat, y ^ j * (y + j) ≤ (y + 1) ^ j * y
  | 0 => by simp
  | j + 1 => by
      have ih := pow_mul_add_le y j
      have hpow : y ^ j ≤ (y + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ y) j
      calc y ^ (j + 1) * (y + (j + 1)) = y * (y ^ j * (y + j)) + y ^ j * y := by ring
        _ ≤ y * ((y + 1) ^ j * y) + (y + 1) ^ j * y :=
            Nat.add_le_add (Nat.mul_le_mul_left y ih) (Nat.mul_le_mul_right y hpow)
        _ = (y + 1) ^ (j + 1) * y := by ring

/-- **Decay exponent.** For `x ≥ 1`, `(x - 1) ^ x * 2 ≤ x ^ x`, i.e. `(1 - 1 / x) ^ x ≤ 1 / 2`. Hence
for a regular space with ratio `(D - 1) / D` one may take `c = D` in `sbi_switching_lemma`. -/
theorem sbi_decay_exponent {x : Nat} (hx : 1 ≤ x) : (x - 1) ^ x * 2 ≤ x ^ x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · have h := pow_mul_add_le y (y + 1)
    have h2 : (y ^ (y + 1) * 2) * y ≤ (y + 1) ^ (y + 1) * y :=
      calc (y ^ (y + 1) * 2) * y ≤ y ^ (y + 1) * (y + (y + 1)) := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ (y + 1) ^ (y + 1) * y := h
    exact Nat.le_of_mul_le_mul_right h2 hy

/-! ## Section 4: Compilation for `Res(k)` Refutations -/

/-- **Union bound with a bad event.** If `|Fs| * |ι| + 2 ^ s * cnt Bad < 2 ^ s * |ι|`, then some
restriction avoids `Bad` and makes every `k`-DNF of `Fs` representable by a decision tree of
height at most `sbiHeight c k s`. -/
theorem sbi_exists_good_restriction {n k num den c : Nat} {ι : Type} [Fintype ι]
    {R : ι → PartialRes n} (hreg : SBIRegular R k num den) (hc : num ^ c * 2 ≤ den ^ c)
    (Fs : List (ResKDNF n)) (hFs : ∀ F ∈ Fs, isKDNF k F = true) (Bad : ι → Prop) (s : Nat)
    (hcount : Fs.length * Fintype.card ι + 2 ^ s * cnt Bad < 2 ^ s * Fintype.card ι) :
    ∃ i, ¬ Bad i ∧ ∀ F ∈ Fs, RepresentableBy F (R i) (sbiHeight c k s) := by
  let H := sbiHeight c k s
  let E : ι → Prop := fun i => Bad i ∨ ∃ F ∈ Fs, sbiFail F H (R i)
  have hE : cnt E ≤ cnt Bad + (Fs.map fun F => cnt (fun i => sbiFail F H (R i))).sum :=
    Nat.le_trans (cnt_or_le _ _) (Nat.add_le_add_left (cnt_exists_le_sum _ Fs) _)
  have hsum := mul_sum_le_of_forall (2 ^ s) (Fintype.card ι)
    (fun F => cnt (fun i => sbiFail F H (R i))) Fs fun F hF =>
      sbi_switching_lemma hreg hc F (hFs F hF) s
  have hlt : cnt E < Fintype.card ι := by
    have h1 : 2 ^ s * cnt E < 2 ^ s * Fintype.card ι := by
      calc 2 ^ s * cnt E
          ≤ 2 ^ s * cnt Bad + 2 ^ s * (Fs.map fun F => cnt (fun i => sbiFail F H (R i))).sum := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hE
        _ ≤ 2 ^ s * cnt Bad + Fs.length * Fintype.card ι := Nat.add_le_add_left hsum _
        _ < 2 ^ s * Fintype.card ι := by omega
    exact Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨i, hi⟩ := exists_not_of_cnt_lt hlt
  refine ⟨i, fun hb => hi (Or.inl hb), fun F hF => ?_⟩
  by_contra hnr
  exact hi (Or.inr ⟨F, hF, hnr⟩)

/-- Every line of the `Res(k)` refutation `π`, restricted by `ρ`, is represented by a decision
tree of height at most `s`. -/
def ShallowDTRefutation {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) (ρ : PartialRes n)
    (s : Nat) : Prop :=
  ∀ st ∈ π.steps, RepresentableBy st.dnf ρ s

/-- **`Res(k)` to shallow decision trees.** If `π.lineCount * |ι| + 2 ^ s * cnt Bad < 2 ^ s * |ι|`,
then a single restriction outside `Bad` represents every line of `π` by a decision tree of height
at most `sbiHeight c k s`. -/
theorem sbi_resK_to_shallow_dt_refutation {n k num den c : Nat} {ι : Type} [Fintype ι]
    {R : ι → PartialRes n} (hreg : SBIRegular R k num den) (hc : num ^ c * 2 ≤ den ^ c)
    {cnf : CNF n} (π : ResKProof k cnf) (Bad : ι → Prop) (s : Nat)
    (hcount : π.lineCount * Fintype.card ι + 2 ^ s * cnt Bad < 2 ^ s * Fintype.card ι) :
    ∃ i, ¬ Bad i ∧ ShallowDTRefutation π (R i) (sbiHeight c k s) := by
  obtain ⟨i, hbad, hgood⟩ := sbi_exists_good_restriction hreg hc (π.steps.map ResKStep.dnf)
    (fun F hF => by
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hF
      exact π.step_isKDNF hst)
    Bad s (by rw [List.length_map]; exact hcount)
  exact ⟨i, hbad, fun st hst => hgood st.dnf (List.mem_map_of_mem hst)⟩

/-- A shallow decision-tree representation of a `Res(k)` refutation yields a narrow DAG-like
Resolution refutation of the restricted CNF (Segerlind–Buss–Impagliazzo, Corollary 5.2, via
`resK_dt_height_to_dagRes_width`). -/
theorem shallowDT_to_narrow_dagRes {n k : Nat} {cnf : CNF n} {π : ResKProof k cnf}
    {ρ : PartialRes n} {s : Nat} (h : ShallowDTRefutation π ρ s) :
    ∃ δ : DAGResProof (applyResCNF ρ cnf), δ.width ≤ max (cnfWidth (applyResCNF ρ cnf)) (3 * s) :=
  resK_dt_height_to_dagRes_width ρ s π h

/-- **`Res(k)` to narrow Resolution under a small restriction.** Under the counting hypothesis of
`sbi_resK_to_shallow_dt_refutation`, some restriction `R i` outside `Bad` turns any `Res(k)`
refutation of `cnf` into a DAG-like Resolution refutation of `applyResCNF (R i) cnf` of width at
most `max (cnfWidth (applyResCNF (R i) cnf)) (3 * sbiHeight c k s)`. -/
theorem sbi_resK_to_narrow_dagRes {n k num den c : Nat} {ι : Type} [Fintype ι]
    {R : ι → PartialRes n} (hreg : SBIRegular R k num den) (hc : num ^ c * 2 ≤ den ^ c)
    {cnf : CNF n} (π : ResKProof k cnf) (Bad : ι → Prop) (s : Nat)
    (hcount : π.lineCount * Fintype.card ι + 2 ^ s * cnt Bad < 2 ^ s * Fintype.card ι) :
    ∃ i, ¬ Bad i ∧ ∃ δ : DAGResProof (applyResCNF (R i) cnf),
      δ.width ≤ max (cnfWidth (applyResCNF (R i) cnf)) (3 * sbiHeight c k s) := by
  obtain ⟨i, hbad, hsh⟩ := sbi_resK_to_shallow_dt_refutation hreg hc π Bad s hcount
  exact ⟨i, hbad, shallowDT_to_narrow_dagRes hsh⟩

end PNP.SBISmallRestrictionSwitchingLemma
