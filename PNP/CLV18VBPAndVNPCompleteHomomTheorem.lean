/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CLV18VPCompleteHomomTheorem
import PNP.CM14Depth3IMMNWLowerBound
import PNP.BenOrCleveWidth3ABPEquivalence

/-!
# `CLV18` Theorems 25–29 & Remark 31: `VNP`-, `VBP`-, and `VF`-Complete Homomorphism Polynomials

Formalizes Sections 4 and 5 (`Theorems 25, 26, 28, 29` and `Remark 31`, with zero black boxes and
zero `OracleRAM`) of Chaugule, Limaye, and Varre (*ECCC TR18-135*,
https://eccc.weizmann.ac.il/report/2018/135/; *COCOON 2019* `doi:10.1007/978-3-030-26176-4_8`;
*ACM ToCT* 13(4):2021, `doi:10.1145/3470858`) over **every** commutative ring `[CommRing R]`:

1. **Valiant Completeness Predicates, `VNP` Closure, & `IMM` in `VBP` (`Section 1`):**
   - Defines `IsVFHard`, `IsVFComplete`, `IsVBPHard`, `IsVBPComplete`, `IsVNPHard`, and
     `IsVNPComplete`, proves `inVNP_of_isPProjection` constructively via `AlgBuilder`, and proves
     `immFamily_inVBP R : InVBP R (immFamily R)`.
2. **Theorem 25 (`Section 2`, Undirected `VNP IH`):**
   - Constructs the spiked bipartite matching family `clv18VNPIHFamily R` (`f_{G_n, H_n, IH}`),
     proves `f_{G_n, H_n, IH} = α_n · Perm_n`, proves `InVNP R`, proves bidirectional
     `IsPPolyEquiv R (clv18VNPIHFamily R) (permanentFamily R)`, and deduces `VNP`-completeness
     from `IsVNPHard R (permanentFamily R)`.
3. **Theorem 26 (`Section 3`, Directed `VNP DH = IDH`, `[CLV18-E6]`):**
   - Constructs the 4-layer tournament/`K_n^{↔}` family `clv18VNPDHFamily R = clv18VNPIDHFamily R`,
     proves rigidity for `n = 1` and `n ≥ 2` (`DH = IDH`), exact degree `4n + 1 + 3 C(n, 2)`,
     `InVNP R`, and `IsPPolyEquiv R _ (permanentFamily R)`.
4. **Theorems 28–29 & Remark 31 (`Section 4`, `VBP` `[CLV18-E3]` & `VF` Completeness):**
   - Proves `IsVBPComplete R (clv18VBPIHFamily R k₁ k₂)` (`k₁, k₂ ≥ 3` distinct odd) and
     `IsVBPComplete R (clv18VBPDHFamily R)` (`= clv18VBPIDHFamily R`) directly from arbitrary
     `ABP R N` and `immFamily R`.
   - Implements inline Brent formula balancing (`ArithCirc R N → AlgFormula R (Fin N)`) and pairs
     it with `BenOrCleveWidth3ABPEquivalence.ben_or_cleve_vf_eq_threeRegSLP_eq_width3ABP` and
     width-3 transvection factorization (`D(dst) * T_+ * D(dst)`) to prove `IsVFComplete R` for
     width-3 `clv18VFIHFamily R k₁ k₂`, `clv18VFDHFamily R`, and `clv18VFIDHFamily R`.
-/

set_option autoImplicit false
namespace PNP.CLV18VBPAndVNPCompleteHomomTheorem

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.CM14Depth3IMMNWLowerBound
open PNP.IteratedMatrixMultCore
open PNP.CLV18SpikedBlockTreeCore
open PNP.CLV18VPCompleteHomomTheorem
open PNP.BenOrCleveThreeRegister
open PNP.BenOrCleveWidth3ABPEquivalence

/-! ## Section 1: Completeness Predicates, `VNP` Closure, & `IMM` in `VBP` -/

/-- A polynomial family `C` is `VF`-hard under Valiant `p`-projections over `R`. -/
def IsVFHard (R : Type) [CommRing R] (C : PolyFamily R) : Prop := ∀ P : PolyFamily R, InVF R P → IsPProjection R P C
/-- A polynomial family `C` is `VF`-complete under Valiant `p`-projections over `R`. -/
def IsVFComplete (R : Type) [CommRing R] (C : PolyFamily R) : Prop := InVF R C ∧ IsVFHard R C
/-- A polynomial family `C` is `VBP`-hard under Valiant `p`-projections over `R`. -/
def IsVBPHard (R : Type) [CommRing R] (C : PolyFamily R) : Prop := ∀ P : PolyFamily R, InVBP R P → IsPProjection R P C
/-- A polynomial family `C` is `VBP`-complete under Valiant `p`-projections over `R`. -/
def IsVBPComplete (R : Type) [CommRing R] (C : PolyFamily R) : Prop := InVBP R C ∧ IsVBPHard R C
/-- A polynomial family `C` is `VNP`-hard under Valiant `p`-projections over `R`. -/
def IsVNPHard (R : Type) [CommRing R] (C : PolyFamily R) : Prop := ∀ P : PolyFamily R, InVNP R P → IsPProjection R P C
/-- A polynomial family `C` is `VNP`-complete under Valiant `p`-projections over `R`. -/
def IsVNPComplete (R : Type) [CommRing R] (C : PolyFamily R) : Prop := InVNP R C ∧ IsVNPHard R C
private theorem list_prod_perm_eq {S α : Type} [CommRing S] {xs ys : List α} (hp : xs.Perm ys) (f : α → S) :
    (xs.map f).prod = (ys.map f).prod := (hp.map f).prod_eq
private theorem list_sum_perm_eq {S α : Type} [AddCommMonoid S] {xs ys : List α} (hp : xs.Perm ys) (f : α → S) :
    (xs.map f).sum = (ys.map f).sum := (hp.map f).sum_eq
private theorem list_prod_finRange_bij {S : Type} [CommRing S] {n : Nat} {σ : Fin n → Fin n}
    (hbij : Function.Bijective σ) (f : Fin n → S) :
    ((List.finRange n).map fun i => f (σ i)).prod = ((List.finRange n).map f).prod := by
  have hp : ((List.finRange n).map σ).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map hbij.1) (List.nodup_finRange n)).mpr fun j => by
      simp only [List.mem_map]; exact ⟨fun ⟨_, _, _⟩ => List.mem_finRange j,
        fun _ => let ⟨i, hi⟩ := hbij.2 j; ⟨i, List.mem_finRange i, hi⟩⟩
  simpa only [List.map_map, Function.comp_def] using list_prod_perm_eq hp f
private theorem ite_true'' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl
private theorem ite_false'' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by split_ifs; rfl
private theorem list_map_const_sum {α : Type} (xs : List α) (m : Nat) : (xs.map fun _ => m).sum = xs.length * m := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
private theorem list_mul_sum {S α : Type} [CommRing S] (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
private theorem list_prod_flatMap {S α β : Type} [CommRing S] (xs : List α) (g : α → List β) (f : β → S) :
    ((xs.flatMap g).map f).prod = (xs.map fun a => ((g a).map f).prod).prod := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons, ih]
private theorem listSumAdd' {S α : Type} [CommRing S] (xs : List α) (f g : α → S) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private theorem listSumMul' {S α : Type} [CommRing S] (xs : List α) (f : α → S) (c : S) :
    (xs.map f).sum * c = (xs.map fun a => f a * c).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
private theorem listSumFlatMap' {S α β : Type} [AddCommMonoid S] (xs : List α) (g : α → List β) (f : β → S) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
private theorem listSumFilter' {S α : Type} [AddCommMonoid S] (xs : List α) (P : α → Bool) (f : α → S) :
    ((xs.filter P).map f).sum = (xs.map fun a => if P a then f a else 0).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => cases hPa : P a <;>
      simp only [List.filter_cons, hPa, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih, zero_add]
private theorem listSumIteSingle' {S α : Type} [AddCommMonoid S] [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) (a₀ : α) (ha₀ : a₀ ∈ xs) (f : α → S) :
    (xs.map fun a => if a = a₀ then f a else 0).sum = f a₀ := by
  induction xs with
  | nil => exact nomatch ha₀
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha₀ with rfl | hmem
      · have h0 : (xs.map fun a => if a = a₀ then f a else 0).sum = 0 := List.sum_eq_zero fun z hz => by
          rw [List.mem_map] at hz; obtain ⟨a, ha, rfl⟩ := hz; exact ite_false'' (fun h => hnd.1 (h ▸ ha))
        rw [ite_true'' rfl, h0, add_zero]
      · rw [ite_false'' (show x ≠ a₀ from fun h => hnd.1 (by rw [h]; exact hmem)), zero_add]; exact ih hnd.2 hmem
private theorem matEntryIdx_div_mod {N : Nat} (i j : Fin N) :
    (matEntryIdx N i j).1 / N = i.1 ∧ (matEntryIdx N i j).1 % N = j.1 :=
  ⟨by dsimp [matEntryIdx]; rw [Nat.mul_comm, Nat.mul_add_div ((Nat.zero_le _).trans_lt j.isLt),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero],
    by dsimp [matEntryIdx]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩
private theorem dEdgeVar_div_mod {N : Nat} (u v : Fin N) :
    (dEdgeVar N u v).1 / N = u.1 ∧ (dEdgeVar N u v).1 % N = v.1 :=
  ⟨by dsimp [dEdgeVar]; rw [Nat.mul_comm, Nat.mul_add_div ((Nat.zero_le _).trans_lt v.isLt),
      Nat.div_eq_of_lt v.isLt, Nat.add_zero],
    by dsimp [dEdgeVar]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]⟩
private theorem uEdgeVar_div_mod {N : Nat} {u v : Fin N} (h : u.1 ≤ v.1) :
    (uEdgeVar N u v).1 / N = u.1 ∧ (uEdgeVar N u v).1 % N = v.1 := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le v.1) v.isLt; dsimp only [uEdgeVar]
  exact ⟨by rw [Nat.min_eq_left h, Nat.max_eq_right h, Nat.mul_comm, Nat.mul_add_div hN,
      Nat.div_eq_of_lt v.isLt, Nat.add_zero],
    by rw [Nat.min_eq_left h, Nat.max_eq_right h, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]⟩
private def emitAtoms {R : Type} {N M : Nat} (emb : Fin N → Fin M) :
    AlgBuilder R M → List (PProjAtom R N) → AlgBuilder R M × List Nat
  | b, [] => (b, [])
  | b, a :: as => let s := match a with | .const c => b.emitConst c | .var i => b.emitVar (emb i)
      let r := emitAtoms emb s.1 as; (r.1, s.2 :: r.2)
private theorem emitAtoms_spec {R S : Type} [CommRing R] [CommRing S] {N M : Nat}
    (emb : Fin N → Fin M) (ι : R →+* S) (x : Fin M → S) (x0 : Fin N → S) (hx : ∀ i : Fin N, x (emb i) = x0 i) :
    ∀ (as : List (PProjAtom R N)) (b : AlgBuilder R M),
      b.IsPrefix (emitAtoms emb b as).1 ∧ (emitAtoms emb b as).1.gates.length = b.gates.length + as.length ∧
      (emitAtoms emb b as).2.length = as.length ∧
      ∀ k (hk : k < as.length), (emitAtoms emb b as).2.getD k 0 < (emitAtoms emb b as).1.gates.length ∧
        (emitAtoms emb b as).1.evalWire ι x ((emitAtoms emb b as).2.getD k 0) = (as[k]'hk).eval ι x0 ∧
        (emitAtoms emb b as).1.wireDeg ((emitAtoms emb b as).2.getD k 0) ≤ 1
  | [], b => ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, rfl, fun _ hk => nomatch hk⟩
  | a :: as, b => by
      dsimp only [emitAtoms]; set s := match a with | .const c => b.emitConst c | .var i => b.emitVar (emb i)
      have hs0 : b.IsPrefix s.1 ∧ s.1.gates.length = b.gates.length + 1 ∧ s.2 < s.1.gates.length ∧
          s.1.evalWire ι x s.2 = a.eval ι x0 ∧ s.1.wireDeg s.2 ≤ 1 := by
        cases a with
        | const c =>
            have hc := b.emitConst_spec c ι x
            exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, by rw [hc.2.2.2.2]; exact Nat.zero_le 1⟩
        | var i =>
            have hv := b.emitVar_spec (emb i) ι x
            exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1.trans (hx i), by rw [hv.2.2.2.2]⟩
      have hih := emitAtoms_spec emb ι x x0 hx as s.1
      refine ⟨hs0.1.trans hih.1, by rw [hih.2.1, hs0.2.1]; simp only [List.length_cons]; omega,
        by simp [hih.2.2.1], fun k hk => ?_⟩
      cases k with
      | zero =>
          simp only [List.getD_cons_zero, List.getElem_cons_zero]
          exact ⟨Nat.lt_of_lt_of_le hs0.2.2.1 hih.1.length_le,
            (hih.1.evalWire_eq hs0.2.2.1 ι x).trans hs0.2.2.2.1,
            by rw [hih.1.wireDeg_eq hs0.2.2.1]; exact hs0.2.2.2.2⟩
      | succ k' =>
          have hk' : k' < as.length := by simp only [List.length_cons] at hk; omega
          simpa only [List.getD_cons_succ, List.getElem_cons_succ] using hih.2.2.2 k' hk'
private def emitFinVars {R : Type} {K M : Nat} (f : Fin K → Fin M) (b : AlgBuilder R M) :
    (k : Nat) → k ≤ K → AlgBuilder R M × List Nat
  | 0, _ => (b, [])
  | k + 1, hk => let p := emitFinVars f b k (by omega); let s := p.1.emitVar (f ⟨k, hk⟩); (s.1, p.2 ++ [s.2])
private theorem emitFinVars_spec {R S : Type} [CommRing R] [CommRing S] {K M : Nat}
    (f : Fin K → Fin M) (ι : R →+* S) (x : Fin M → S) : ∀ (k : Nat) (hk : k ≤ K) (b : AlgBuilder R M),
      b.IsPrefix (emitFinVars f b k hk).1 ∧ (emitFinVars f b k hk).1.gates.length = b.gates.length + k ∧
      (emitFinVars f b k hk).2.length = k ∧
      ∀ (u : Nat) (hu : u < k), (emitFinVars f b k hk).2.getD u 0 < (emitFinVars f b k hk).1.gates.length ∧
        (emitFinVars f b k hk).1.evalWire ι x ((emitFinVars f b k hk).2.getD u 0) =
          x (f ⟨u, Nat.lt_of_lt_of_le hu hk⟩) ∧ (emitFinVars f b k hk).1.wireDeg ((emitFinVars f b k hk).2.getD u 0) = 1
  | 0, _, b => ⟨AlgBuilder.IsPrefix.refl b, Nat.add_zero _, rfl, fun _ hu => nomatch hu⟩
  | k + 1, hk, b => by
      dsimp only [emitFinVars]; have hih := emitFinVars_spec f ι x k (by omega) b
      set prev := emitFinVars f b k (by omega); have hs := prev.1.emitVar_spec (f ⟨k, hk⟩) ι x
      refine ⟨hih.1.trans hs.1, by rw [hs.2.1, hih.2.1]; omega, by simp [hih.2.2.1], fun u hu => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq_u
      · have hu1 : u < prev.2.length := by rw [hih.2.2.1]; exact hlt
        have heq : (prev.2 ++ [(prev.1.emitVar (f ⟨k, hk⟩)).2]).getD u 0 = prev.2.getD u 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hu1, ← List.getD_eq_getElem?_getD]
        have hlt1 := (hih.2.2.2 u hlt).1; refine ⟨by rw [heq]; exact Nat.lt_of_lt_of_le hlt1 hs.1.length_le, ?_, ?_⟩
        · rw [heq, hs.1.evalWire_eq hlt1 ι x]; exact (hih.2.2.2 u hlt).2.1
        · rw [heq, hs.1.wireDeg_eq hlt1]; exact (hih.2.2.2 u hlt).2.2
      · subst heq_u
        have heq : (prev.2 ++ [(prev.1.emitVar (f ⟨u, hk⟩)).2]).getD u 0 = (prev.1.emitVar (f ⟨u, hk⟩)).2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hih.2.2.1]), hih.2.2.1, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        rw [heq]; exact ⟨hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
/-- **Downward `p`-Projection Closure of `VNP` (`inVNP_of_isPProjection`):**
If `P ≤_p Q`, `P.numVars` is polynomially bounded, and `Q ∈ InVNP R`, then `P ∈ InVNP R`
over every commutative ring `[CommRing R]`. -/
theorem inVNP_of_isPProjection {R : Type} [CommRing R] {P Q : PolyFamily R}
    (hvP : IsPolyBounded P.numVars) (hPQ : IsPProjection R P Q) (hQ : InVNP R Q) : InVNP R P := by
  obtain ⟨m, σ, hm, hproj⟩ := hPQ; obtain ⟨hvQ, wQ, CQ, cs, ks, cd, kd, hwQ, hszQ, hdegQ, hevQ⟩ := hQ
  let emb : (n : Nat) → Fin (P.numVars n) → Fin (P.numVars n + wQ (m n)) := fun n i => ⟨i.1, Nat.lt_add_right _ i.isLt⟩
  let wf : (n : Nat) → Fin (wQ (m n)) → Fin (P.numVars n + wQ (m n)) := fun n r => ⟨P.numVars n + r.1, by omega⟩
  let b0 := fun n => AlgBuilder.init R (P.numVars n + wQ (m n))
  let r1 := fun n => emitAtoms (emb n) (b0 n) ((List.finRange (Q.numVars (m n))).map (σ n))
  let r2 := fun n => emitFinVars (wf n) (r1 n).1 (wQ (m n)) (le_refl _)
  let varWires := fun n (u : Fin (Q.numVars (m n) + wQ (m n))) =>
    if _ : u.1 < Q.numVars (m n) then (r1 n).2.getD u.1 0 else (r2 n).2.getD (u.1 - Q.numVars (m n)) 0
  let buildP : (n : Nat) → AlgCircuit R (P.numVars n + wQ (m n)) := fun n =>
    let r3 := (r2 n).1.embedCircuit (CQ (m n)) (varWires n); r3.1.toCircuit r3.2
  have hw_comp := isPolyBounded_comp hwQ hm; have hvQ_comp := isPolyBounded_comp hvQ hm
  have hsz_comp : IsPolyBounded (fun n => (CQ (m n)).numGates) := isPolyBounded_comp (f := fun k => (CQ k).numGates)
    ⟨cs, ks, fun k => Nat.le_trans (by change (CQ k).gates.length ≤ (CQ k).gates.length + 1; omega) (hszQ k)⟩ hm
  obtain ⟨csP, ksP, hcsP⟩ := isPolyBounded_add (isPolyBounded_const 4)
    (isPolyBounded_add hvQ_comp (isPolyBounded_add hw_comp hsz_comp))
  obtain ⟨cdP, kdP, hcdP⟩ := isPolyBounded_comp ⟨cd, kd, hdegQ⟩ hm
  have h1_fn (n : Nat) := emitAtoms_spec (emb n) (RingHom.id R) (fun _ => 0) (fun _ => 0) (fun _ => rfl)
    ((List.finRange (Q.numVars (m n))).map (σ n)) (b0 n)
  have h2_fn (n : Nat) := emitFinVars_spec (wf n) (RingHom.id R) (fun _ => 0) (wQ (m n)) (le_refl _) (r1 n).1
  have h3_fn (n : Nat) := let hs0 := (AlgBuilder.init_seeded R (P.numVars n + wQ (m n))).1
    let hs2 : (r2 n).1.Seeded := (hs0.mono (h1_fn n).1).mono (h2_fn n).1
    (r2 n).1.embedCircuit_spec hs2 (CQ (m n)) (varWires n) (fun u => by
      have hu_lt := u.isLt; dsimp only [varWires]; split_ifs with hu
      · exact Nat.lt_of_lt_of_le ((h1_fn n).2.2.2 u.1 (by simp [hu])).1 (h2_fn n).1.length_le
      · exact ((h2_fn n).2.2.2 _ (by omega)).1) (RingHom.id R) (fun _ => 0)
  refine ⟨hvP, (fun n => wQ (m n)), buildP, csP, ksP, cdP, kdP, hw_comp, fun n => ?_, fun n => ?_, ?_⟩
  · dsimp only [buildP, AlgCircuit.size, AlgBuilder.toCircuit]
    have hlen_sum : (r1 n).1.gates.length = 3 + Q.numVars (m n) := by
      simpa [r1, b0, AlgBuilder.init, List.length_map, List.length_finRange] using (h1_fn n).2.1
    have hbd := hcsP n; dsimp only at hbd; change _ + 1 ≤ _
    rw [(h3_fn n).2.1, (h2_fn n).2.1, hlen_sum]; omega
  · dsimp only [buildP]; rw [AlgBuilder.formalDegree_toCircuit]
    have hd1 := (h3_fn n).2.2.2.2 1 fun u => by
      have hu_lt := u.isLt; dsimp only [varWires]; split_ifs with hu
      · rw [(h2_fn n).1.wireDeg_eq ((h1_fn n).2.2.2 u.1 (by simp [hu])).1]
        exact ((h1_fn n).2.2.2 u.1 (by simp [hu])).2.2
      · exact Nat.le_of_eq ((h2_fn n).2.2.2 _ (by omega)).2.2
    rw [Nat.mul_one] at hd1; exact hd1.trans (hcdP n)
  · intro S _ ι n x; rw [← hproj ι n x, hevQ ι (m n) (fun j => (σ n j).eval ι x)]
    congr 1; apply List.map_congr_left; intro e _; dsimp only [buildP]; rw [AlgBuilder.evalHom_toCircuit]
    let xe := concatBoolWitness x e
    have hxe : ∀ i : Fin (P.numVars n), xe (emb n i) = x i := fun i => by simp [xe, concatBoolWitness, emb]
    have hs0 := (AlgBuilder.init_seeded R (P.numVars n + wQ (m n))).1
    have h1 := emitAtoms_spec (emb n) ι xe x hxe ((List.finRange (Q.numVars (m n))).map (σ n)) (b0 n)
    have h2 := emitFinVars_spec (wf n) ι xe (wQ (m n)) (le_refl _) (r1 n).1
    have h3 := (r2 n).1.embedCircuit_spec ((hs0.mono h1.1).mono h2.1) (CQ (m n)) (varWires n) (fun u => by
      have hu_lt := u.isLt; dsimp only [varWires]; split_ifs with hu
      · exact Nat.lt_of_lt_of_le (h1.2.2.2 u.1 (by simp [hu])).1 h2.1.length_le
      · exact (h2.2.2.2 _ (by omega)).1) ι xe
    rw [h3.2.2.2.1]; congr 1; funext u; have hu_lt := u.isLt; dsimp only [varWires]; split_ifs with hu
    · have hspec := h1.2.2.2 u.1 (by simp [hu]); rw [h2.1.evalWire_eq hspec.1 ι xe, hspec.2.1]
      simp [List.getElem_map, List.getElem_finRange, concatBoolWitness, hu]
    · have hu2 : u.1 - Q.numVars (m n) < wQ (m n) := by omega
      rw [(h2.2.2.2 _ hu2).2.1]
      have hnot : ¬ (P.numVars n + (u.1 - Q.numVars (m n)) < P.numVars n) := by omega
      simp [wf, xe, concatBoolWitness, hnot, hu]
private theorem evalABPVerts_getD_lt' {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (φ : F →+* R) (x : Fin n → R) :
    ∀ {k m : Nat}, k < m → (evalABPVerts src edges φ x m).getD k 0 = (evalABPVerts src edges φ x (k + 1)).getD k 0
  | _, 0, h => nomatch h
  | k, m + 1, h => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · dsimp only [evalABPVerts]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hlt), ← List.getD_eq_getElem?_getD]
        exact evalABPVerts_getD_lt' src edges φ x hlt
      · rfl
private theorem evalABPVerts_getD_step' {F R : Type} [CommRing F] [CommRing R] {n : Nat}
    (src : Nat) (edges : List (ABPEdge F n)) (hwf : ∀ e ∈ edges, e.u < e.v) (φ : F →+* R) (x : Fin n → R)
    {k m : Nat} (hkm : k < m) : (evalABPVerts src edges φ x m).getD k 0 = (if k = src then 1 else 0) +
      ((edges.filter fun e => e.v == k).map fun e => (evalABPVerts src edges φ x m).getD e.u 0 *
        e.label.eval φ x).sum := by
  rw [evalABPVerts_getD_lt' src edges φ x hkm]; dsimp only [evalABPVerts]
  have hlen_eval : (evalABPVerts src edges φ x k).length = k := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_eval]), hlen_eval, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some, stepABPVal, hlen_eval]
  congr 1; congr 1; refine List.map_congr_left fun e he => ?_
  simp only [List.mem_filter, beq_iff_eq] at he; have hlt : e.u < k := he.2 ▸ hwf e he.1
  rw [evalABPVerts_getD_lt' src edges φ x hlt, evalABPVerts_getD_lt' src edges φ x (Nat.lt_trans hlt hkm)]

/-! ## Section 2: Theorem 25 — `VNP`-Completeness of Undirected `IH` (`clv18VNPIHFamily R`) -/
private def vnpILen (n : Nat) (isRight : Bool) (idx : Nat) : Nat := if isRight then 2 * n + 3 else 2 * idx + 3
private def vnpIVertList (n : Nat) : List (Bool × Nat × Nat) :=
  if n = 0 then []
  else [false, true].flatMap fun r => (List.range n).flatMap fun i =>
    (List.range (vnpILen n r i + 1)).map fun p => (r, i, p)
private theorem mem_vnpIVertList_iff (n : Nat) (isRight : Bool) (idx pos : Nat) :
    (isRight, idx, pos) ∈ vnpIVertList n ↔ 0 < n ∧ idx < n ∧ pos < vnpILen n isRight idx + 1 := by
  unfold vnpIVertList; split_ifs with hn; · simp [hn]
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, _, hi, _, hp, h⟩ => by rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨Nat.pos_of_ne_zero hn, hi, hp⟩,
      fun ⟨_, hi, hp⟩ => ⟨isRight, by cases isRight <;> simp, idx, hi, pos, hp, rfl, rfl, rfl⟩⟩
private theorem vnpIVertList_nodup (n : Nat) : (vnpIVertList n).Nodup := by
  unfold vnpIVertList; split_ifs; exact List.nodup_nil
  refine List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_flatMap.mpr ⟨fun _ _ =>
    List.nodup_range.map (fun _ _ h => by injection h with _ h; injection h),
    List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne => List.disjoint_left.mpr fun _ h1 h2 => by
      simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      injection h2 with _ h2'; injection h2' with h2''; exact hne h2''.symm⟩,
    (by decide : ([false, true] : List Bool).Nodup).pairwise_of_forall_ne fun _ _ _ _ hne =>
      List.disjoint_left.mpr fun _ h1 h2 => by
        simp only [List.mem_flatMap, List.mem_map] at h1 h2; obtain ⟨_, _, _, _, rfl⟩ := h1
        obtain ⟨_, _, _, _, h2⟩ := h2; injection h2 with h2'; exact hne h2'.symm⟩
private def vnpIEnum (n : Nat) : { v : Bool × Nat × Nat // v ∈ vnpIVertList n } ≃ Fin (vnpIVertList n).length :=
  enumEquiv (vnpIVertList n).attach (fun v => List.mem_attach _ v) (List.nodup_attach.mpr (vnpIVertList_nodup n))
    |>.trans (finCongr List.length_attach)
private abbrev vnpINumV (n : Nat) : Nat := (vnpIVertList n).length
private def vnpIVertex (n : Nat) (hn : 0 < n) (isRight : Bool) (idx pos : Nat) : Fin (vnpINumV n) :=
  if hv : (isRight, idx, pos) ∈ vnpIVertList n then vnpIEnum n ⟨_, hv⟩
  else vnpIEnum n ⟨(false, 0, 1), (mem_vnpIVertList_iff n false 0 1).mpr ⟨hn, hn, by simp [vnpILen]⟩⟩
private abbrev vnpIDecode (n : Nat) (v : Fin (vnpINumV n)) : Bool × Nat × Nat := ((vnpIEnum n).symm v).1
private theorem vnpIDecode_mem (n : Nat) (v : Fin (vnpINumV n)) : vnpIDecode n v ∈ vnpIVertList n :=
  ((vnpIEnum n).symm v).2
private theorem vnpIDecode_vertex {n : Nat} {hn : 0 < n} {r : Bool} {idx pos : Nat}
    (hv : (r, idx, pos) ∈ vnpIVertList n) : vnpIDecode n (vnpIVertex n hn r idx pos) = (r, idx, pos) := by
  simp [vnpIDecode, vnpIVertex, hv]
private theorem vnpIVertex_inj_decode {n : Nat} {u v : Fin (vnpINumV n)} (h : vnpIDecode n u = vnpIDecode n v) :
    u = v := (vnpIEnum n).symm.injective (Subtype.ext h)
private def vnpIAdjB (isComp : Bool) (n : Nat) (a b : Bool × Nat × Nat) : Bool :=
  (a.1 == false && b.1 == true && a.2.2 == 1 && b.2.2 == 1 && (isComp || a.2.1 == b.2.1)) ||
  (a.1 == b.1 && a.2.1 == b.2.1 && (let L := vnpILen n a.1 a.2.1
    (a.2.2 == 0 && b.2.2 == L) || (a.2.2 < L && b.2.2 == (a.2.2 + 1) % L)))
private def vnpICycEdges (n : Nat) (r : Bool) (idx : Fin n) :
    List ({ v : Bool × Nat × Nat // v ∈ vnpIVertList n } × { v : Bool × Nat × Nat // v ∈ vnpIVertList n }) :=
  let hn := Nat.lt_of_le_of_lt (Nat.zero_le idx.1) idx.isLt; let L := vnpILen n r idx.1
  have hL3 : 3 ≤ L := by dsimp only [L]; unfold vnpILen; split_ifs <;> omega
  let mkV := fun p (hp : p < L + 1) =>
    (⟨(r, idx.1, p), (mem_vnpIVertList_iff n r idx.1 p).mpr ⟨hn, idx.isLt, hp⟩⟩ :
      { v : Bool × Nat × Nat // v ∈ vnpIVertList n })
  (mkV 0 (by omega), mkV L (Nat.lt_succ_self L)) ::
    (List.finRange L).map fun p =>
      (mkV p.1 (by omega), mkV ((p.1 + 1) % L) (Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))))
private def vnpIGCorePairs (n : Nat) :
    List ({ v : Bool × Nat × Nat // v ∈ vnpIVertList n } × { v : Bool × Nat × Nat // v ∈ vnpIVertList n }) :=
  (List.finRange n).map fun i => let hn := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
    (⟨(false, i.1, 1), (mem_vnpIVertList_iff n false i.1 1).mpr ⟨hn, i.isLt, by simp [vnpILen]⟩⟩,
     ⟨(true, i.1, 1), (mem_vnpIVertList_iff n true i.1 1).mpr ⟨hn, i.isLt, by simp [vnpILen]⟩⟩)
private def vnpIScaffPairs (n : Nat) :
    List ({ v : Bool × Nat × Nat // v ∈ vnpIVertList n } × { v : Bool × Nat × Nat // v ∈ vnpIVertList n }) :=
  [false, true].flatMap fun r => (List.finRange n).flatMap (vnpICycEdges n r)
private abbrev vnpIG (n : Nat) : UGraph :=
  ⟨vnpINumV n, (vnpIGCorePairs n ++ vnpIScaffPairs n).map fun p => (vnpIEnum n p.1, vnpIEnum n p.2)⟩
private abbrev vnpIH (n : Nat) : UGraph :=
  ⟨vnpINumV n, ((vnpIVertList n).attach.flatMap fun u => (vnpIVertList n).attach.filterMap fun v =>
    if vnpIAdjB true n u.1 v.1 then some (u, v) else none).map fun p => (vnpIEnum n p.1, vnpIEnum n p.2)⟩
private theorem vnpIG_adj_iff (n : Nat) (u v : Fin (vnpINumV n)) :
    (vnpIG n).adj u v = true ↔ vnpIAdjB false n (vnpIDecode n u) (vnpIDecode n v) = true ∨
      vnpIAdjB false n (vnpIDecode n v) (vnpIDecode n u) = true := by
  change (mkUGraph (vnpIEnum n) _).adj u v = true ↔ _
  rw [← (vnpIEnum n).apply_symm_apply u, ← (vnpIEnum n).apply_symm_apply v, mkUGraph_adj_iff]
  have mem_iff : ∀ a b : { w // w ∈ vnpIVertList n },
      (a, b) ∈ vnpIGCorePairs n ++ vnpIScaffPairs n ↔ vnpIAdjB false n a.1 b.1 = true := by
    rintro ⟨⟨ar, ai, ap⟩, ha⟩ ⟨⟨br, bi, bp⟩, hb⟩; have ha' := (mem_vnpIVertList_iff n _ _ _).mp ha
    simp only [List.mem_append, vnpIGCorePairs, vnpIScaffPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq, Subtype.ext_iff, vnpICycEdges, vnpIAdjB,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_or]
    constructor
    · rintro (⟨i, h1, h2⟩ | ⟨r, _, i, hc⟩)
      · rcases h1 with ⟨rfl, rfl, rfl⟩; rcases h2 with ⟨rfl, rfl, rfl⟩; exact Or.inl ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · rcases hc with ⟨⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩⟩ | ⟨p, ⟨h11, h12, h13⟩, ⟨h21, h22, h23⟩⟩
        · subst h11 h12 h13 h21 h22 h23; exact Or.inr ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · subst h11 h12 h13 h21 h22 h23; exact Or.inr ⟨⟨rfl, rfl⟩, Or.inr ⟨p.isLt, rfl⟩⟩
    · rintro (⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩)
      · left; subst h1 h2 h3 h4 h5; exact ⟨⟨ai, ha'.2.1⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
      · right; subst h1 h2 h3 h4
        exact ⟨ar, by cases ar <;> simp, ⟨ai, ha'.2.1⟩, Or.inl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
      · right; subst h1 h2 h4
        exact ⟨ar, by cases ar <;> simp, ⟨ai, ha'.2.1⟩, Or.inr ⟨⟨ap, h3⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
  simp only [vnpIDecode, Equiv.symm_apply_apply]; exact or_congr (mem_iff _ _) (mem_iff _ _)
private theorem vnpIH_adj_iff (n : Nat) (u v : Fin (vnpINumV n)) :
    (vnpIH n).adj u v = true ↔ vnpIAdjB true n (vnpIDecode n u) (vnpIDecode n v) = true ∨
      vnpIAdjB true n (vnpIDecode n v) (vnpIDecode n u) = true := by
  change (mkUGraphFromAdj (vnpIEnum n) (vnpIVertList n).attach _).adj u v = true ↔ _
  have hadj := mkUGraphFromAdj_adj_iff (vnpIEnum n) (vnpIVertList n).attach (fun x => List.mem_attach _ x)
    (fun a b => vnpIAdjB true n a.1 b.1) ((vnpIEnum n).symm u) ((vnpIEnum n).symm v)
  rwa [(vnpIEnum n).apply_symm_apply u, (vnpIEnum n).apply_symm_apply v] at hadj
private theorem vnpIH_noncore_adj {n idx pos : Nat} {rb : Bool} (hn : 0 < n) (hi : idx < n)
    (hp1 : pos ≠ 1) (hpL : pos < vnpILen n rb idx + 1) {w : Fin (vnpINumV n)}
    (hadj : (vnpIH n).adj (vnpIVertex n hn rb idx pos) w = true) :
    let L := vnpILen n rb idx; let q := (vnpIDecode n w).2.2
    w = vnpIVertex n hn rb idx q ∧
      ((pos = 0 ∧ q = L) ∨ (pos < L ∧ q = (pos + 1) % L) ∨ (q = 0 ∧ pos = L) ∨ (q < L ∧ (q + 1) % L = pos)) := by
  have hm := (mem_vnpIVertList_iff n rb idx pos).mpr ⟨hn, hi, hpL⟩; rw [vnpIH_adj_iff, vnpIDecode_vertex hm] at hadj
  have hL3 : 3 ≤ vnpILen n rb idx := by unfold vnpILen; split_ifs <;> omega
  set dw := vnpIDecode n w; have hwmem := (mem_vnpIVertList_iff n dw.1 dw.2.1 dw.2.2).mp (vnpIDecode_mem n w)
  simp only [vnpIAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.true_or] at hadj
  rcases hadj with (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, h2⟩, hc⟩) | (⟨⟨_, h1⟩, _⟩ | ⟨⟨h1, h2⟩, hc⟩)
  · omega
  · have hlt : dw.2.2 < vnpILen n rb idx + 1 := by
      rcases hc with ⟨_, hl⟩ | ⟨_, hm2⟩; rw [hl]; omega; rw [hm2]; exact Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))
    exact ⟨vnpIVertex_inj_decode (by
        rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n rb idx _).mpr ⟨hn, hi, hlt⟩)]
        exact Prod.ext h1.symm (Prod.ext h2.symm rfl)), hc.elim Or.inl (fun hb => Or.inr (Or.inl hb))⟩
  · omega
  · have hLw : vnpILen n dw.1 dw.2.1 = vnpILen n rb idx := by rw [h1, h2]
    rw [hLw] at hc; have hlt : dw.2.2 < vnpILen n rb idx + 1 := by rcases hc with ⟨_, hl⟩ | ⟨hl, _⟩ <;> omega
    exact ⟨vnpIVertex_inj_decode (by
        rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n rb idx _).mpr ⟨hn, hi, hlt⟩)]
        exact Prod.ext h1 (Prod.ext h2 rfl)),
      hc.elim (fun ha => Or.inr (Or.inr (Or.inl ha))) (fun ⟨hlt', hm2⟩ => Or.inr (Or.inr (Or.inr ⟨hlt', hm2.symm⟩)))⟩
private theorem vnpI_cid_unpack (b : Bool) (idx : Nat) :
    ((if b then 1 else 0) + 2 * idx) / 2 = idx ∧ decide (((if b then 1 else 0) + 2 * idx) % 2 = 1) = b := by
  cases b <;> (simp; try omega)
private theorem vnpIH_hci {n cid len pos : Nat} (hex : ∃ z : Fin (vnpINumV n),
    (if (vnpIDecode n z).2.2 = 1 then none else some ((if (vnpIDecode n z).1 then 1 else 0) +
      2 * (vnpIDecode n z).2.1, vnpILen n (vnpIDecode n z).1 (vnpIDecode n z).2.1, (vnpIDecode n z).2.2)) =
      some (cid, len, pos)) :
    ∃ z : Fin (vnpINumV n), (vnpIDecode n z).2.1 < n ∧ decide (cid % 2 = 1) = (vnpIDecode n z).1 ∧
      cid / 2 = (vnpIDecode n z).2.1 ∧ len = vnpILen n (vnpIDecode n z).1 (vnpIDecode n z).2.1 ∧
      (if (vnpIDecode n z).1 then 1 else 0) + 2 * (vnpIDecode n z).2.1 = cid := by
  obtain ⟨z, hz⟩ := hex; by_cases h1 : (vnpIDecode n z).2.2 = 1
  · simp [h1] at hz
  · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hz; rcases hz with ⟨rfl, rfl, _⟩
    obtain ⟨_, hi, _⟩ := (mem_vnpIVertList_iff n _ _ _).mp (vnpIDecode_mem n z)
    obtain ⟨hdiv, hrb⟩ := vnpI_cid_unpack (vnpIDecode n z).1 (vnpIDecode n z).2.1; exact ⟨z, hi, hrb, hdiv, rfl, rfl⟩
private def vnpIHSpec (n : Nat) (hn : 0 < n) : BipartiteSpikedSpec (vnpIH n) where
  color v := (vnpIDecode n v).1; isCore v := decide ((vnpIDecode n v).2.2 = 1)
  cycleInfo v := let d := vnpIDecode n v
    if d.2.2 = 1 then none else some ((if d.1 then 1 else 0) + 2 * d.2.1, vnpILen n d.1 d.2.1, d.2.2)
  attachVert cid := vnpIVertex n hn (cid % 2 = 1) (cid / 2) 1
  cycleVert cid pos := vnpIVertex n hn (cid % 2 = 1) (cid / 2) pos
  core_bipartite u v hu hv hadj := by
    simp only [decide_eq_true_eq] at hu hv; have hadj' := (vnpIH_adj_iff n u v).mp hadj
    simp only [vnpIAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj'
    rcases hadj' with (⟨⟨⟨h1, h2⟩, _⟩, _⟩ | ⟨_, hc⟩) | (⟨⟨⟨h1, h2⟩, _⟩, _⟩ | ⟨_, hc⟩)
    · rw [h1.1, h1.2]; decide
    · exfalso; rcases hc with ⟨h, _⟩ | ⟨_, hm⟩; omega
      have hlen3 : 3 ≤ vnpILen n (vnpIDecode n u).1 (vnpIDecode n u).2.1 := by unfold vnpILen; split_ifs <;> omega
      rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
    · rw [h1.1, h1.2]; decide
    · exfalso; rcases hc with ⟨h, _⟩ | ⟨_, hm⟩; omega
      have hlen3 : 3 ≤ vnpILen n (vnpIDecode n v).1 (vnpIDecode n v).2.1 := by unfold vnpILen; split_ifs <;> omega
      rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
  nonCore_exists x hx := ⟨_, _, _, ite_false'' (decide_eq_false_iff_not.mp hx)⟩
  nonCore_spec x cid len pos hci := by
    have hmem := vnpIDecode_mem n x; obtain ⟨_, hi, hp⟩ := (mem_vnpIVertList_iff n _ _ _).mp hmem
    have hi' : (vnpIDecode n x).2.1 < n := hi
    have hp' : (vnpIDecode n x).2.2 < vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 + 1 := hp
    dsimp only at hci; by_cases h1 : (vnpIDecode n x).2.2 = 1
    · simp [h1] at hci
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci; rcases hci with ⟨rfl, rfl, rfl⟩
      obtain ⟨hdiv, hrb⟩ := vnpI_cid_unpack (vnpIDecode n x).1 (vnpIDecode n x).2.1
      have hL3 : 3 ≤ vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 ∧
          vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 % 2 = 1 := by unfold vnpILen; split_ifs <;> omega
      have hxv : x = vnpIVertex n hn (vnpIDecode n x).1 (vnpIDecode n x).2.1 (vnpIDecode n x).2.2 :=
        vnpIVertex_inj_decode (vnpIDecode_vertex hmem).symm
      refine ⟨by simp [h1], hL3.1, hL3.2, h1, Nat.lt_succ_iff.mp hp', by rw [hdiv, hrb]; exact hxv,
        fun hlen w hw => ?_, fun hp0 w hw => ?_, fun hp2 hplt w hw => ?_⟩
      · obtain ⟨hw_eq, ⟨h0, _⟩ | ⟨hltL, _⟩ | ⟨hw0, _⟩ | ⟨_, hm2⟩⟩ := vnpIH_noncore_adj hn hi' h1 hp' (hxv ▸ hw)
        · exact absurd h0 (by rw [hlen]; omega)
        · exact absurd hltL (by rw [hlen]; exact Nat.lt_irrefl _)
        · rw [hw_eq, hw0, hdiv, hrb]
        · exact absurd hm2 (by
            have hm := Nat.mod_lt ((vnpIDecode n w).2.2 + 1) (Nat.lt_of_lt_of_le (by omega) hL3.1)
            rw [hlen]; exact Nat.ne_of_lt hm)
      · obtain ⟨hw_eq, ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨_, hposL⟩ | ⟨hw_lt, hq2⟩⟩ := vnpIH_noncore_adj hn hi' h1 hp' (hxv ▸ hw)
        · right; right; rw [hw_eq, hq, hdiv, hrb]
        · left; rw [hw_eq, hq, hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), hdiv, hrb]
        · exact absurd hposL (by rw [hp0]; omega)
        · right; left; rw [hp0] at hq2
          have hlt2 : (vnpIDecode n w).2.2 + 1 = vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 := by
            by_contra hne; rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne hw_lt hne)] at hq2; omega
          rw [hw_eq, show (vnpIDecode n w).2.2 =
            vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 - 1 by omega, hdiv, hrb]
      · obtain ⟨hw_eq, ⟨h0, _⟩ | ⟨_, hq⟩ | ⟨_, hposL⟩ | ⟨hw_lt, hq2⟩⟩ := vnpIH_noncore_adj hn hi' h1 hp' (hxv ▸ hw)
        · exact absurd h0 (by omega)
        · right; rw [hw_eq, hq, hdiv, hrb]; split_ifs with he
          · rw [he, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne hplt he)]
        · exact absurd hposL (Nat.ne_of_lt hplt)
        · left; have hlt2 : (vnpIDecode n w).2.2 + 1 < vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 := by
            by_contra hge
            have hsm : (vnpIDecode n w).2.2 + 1 = vnpILen n (vnpIDecode n x).1 (vnpIDecode n x).2.1 := by omega
            rw [hsm, Nat.mod_self] at hq2; omega
          rw [Nat.mod_eq_of_lt hlt2] at hq2
          rw [hw_eq, show (vnpIDecode n w).2.2 = (vnpIDecode n x).2.2 - 1 by omega, hdiv, hrb]
          split_ifs with h2; rw [h2]; rfl
  cycleVert_one _ := rfl
  attachVert_core cid := by
    simp only [decide_eq_true_eq]; by_cases hi : cid / 2 < n
    · rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n _ _ 1).mpr ⟨hn, hi, by unfold vnpILen; split_ifs <;> omega⟩)]
    · dsimp only [vnpIVertex]; split_ifs with hm
      · exact absurd ((mem_vnpIVertList_iff n _ _ _).mp hm).2.1 hi
      · simp [vnpIDecode]
  cycleVert_zero cid len pos x hci := by
    have hmem := vnpIDecode_mem n x; obtain ⟨_, hxi, _⟩ := (mem_vnpIVertList_iff n _ _ _).mp hmem
    have hxi' : (vnpIDecode n x).2.1 < n := hxi; dsimp only at hci; by_cases h1 : (vnpIDecode n x).2.2 = 1
    · simp [h1] at hci
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hci; rcases hci with ⟨rfl, rfl, _⟩
      refine ⟨vnpIVertex n hn (vnpIDecode n x).1 (vnpIDecode n x).2.1 0, ?_⟩
      dsimp only; rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n _ _ 0).mpr ⟨hn, hxi', Nat.zero_lt_succ _⟩)]; simp
  cycleVert_inj cid len p1 p2 hp1 hp2 hex heq := by
    obtain ⟨z, hi, hrb, hdiv, rfl, _⟩ := vnpIH_hci hex
    have hm1 := (mem_vnpIVertList_iff n (vnpIDecode n z).1 (vnpIDecode n z).2.1 p1).mpr ⟨hn, hi, by omega⟩
    have hm2 := (mem_vnpIVertList_iff n (vnpIDecode n z).1 (vnpIDecode n z).2.1 p2).mpr ⟨hn, hi, by omega⟩
    simp only [hdiv, hrb] at heq; have hc := congrArg (vnpIDecode n) heq
    rw [vnpIDecode_vertex hm1, vnpIDecode_vertex hm2] at hc; exact (Prod.ext_iff.mp (Prod.ext_iff.mp hc).2).2
  cycleVert_info cid len p hex hp1 hpL := by
    obtain ⟨z, hi, hrb, hdiv, rfl, hcid⟩ := vnpIH_hci hex
    have hpm := (mem_vnpIVertList_iff n (vnpIDecode n z).1 (vnpIDecode n z).2.1 p).mpr ⟨hn, hi, by omega⟩
    simp only [hdiv, hrb]; rw [vnpIDecode_vertex hpm]; simp [hp1, hcid]
  cycle_adj_iff cid len hex p1 p2 hp1 hp2 := by
    obtain ⟨z, hi, hrb, hdiv, rfl, _⟩ := vnpIH_hci hex
    have hm1 := (mem_vnpIVertList_iff n (vnpIDecode n z).1 (vnpIDecode n z).2.1 p1).mpr ⟨hn, hi, by omega⟩
    have hm2 := (mem_vnpIVertList_iff n (vnpIDecode n z).1 (vnpIDecode n z).2.1 p2).mpr ⟨hn, hi, by omega⟩
    simp only [hdiv, hrb]; rw [show ((vnpIH n).adj (vnpIVertex n hn _ _ p1) (vnpIVertex n hn _ _ p2) = true) ↔ _
      from vnpIH_adj_iff n _ _, vnpIDecode_vertex hm1, vnpIDecode_vertex hm2]
    simp only [vnpIAdjB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; constructor
    · rintro ((⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, hm⟩⟩) |
        (⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, hm⟩⟩)) <;> simp_all
    · rintro (h | h) <;> [left; right] <;> right <;> exact ⟨by simp, Or.inr ⟨by assumption, h.symm⟩⟩
private def vnpIMapRaw (n : Nat) (σ : Fin n → Fin n) (d : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if d.1 then (true, if h : d.2.1 < n then (σ ⟨d.2.1, h⟩).1 else d.2.1, d.2.2) else d
private def vnpIMap (n : Nat) (hn : 0 < n) (σ : Fin n → Fin n) (v : Fin (vnpINumV n)) : Fin (vnpINumV n) :=
  let d := vnpIDecode n v
  if d.1 then if h : d.2.1 < n then vnpIVertex n hn true (σ ⟨d.2.1, h⟩).1 d.2.2 else v else v
private theorem vnpIMap_decode {n : Nat} (hn : 0 < n) (σ : Fin n → Fin n) (v : Fin (vnpINumV n)) :
    vnpIDecode n (vnpIMap n hn σ v) = vnpIMapRaw n σ (vnpIDecode n v) := by
  have hmem := (mem_vnpIVertList_iff n _ _ _).mp (vnpIDecode_mem n v); have hlt := hmem.2.1; have h22 := hmem.2.2
  dsimp only [vnpIMap, vnpIMapRaw]; cases hr : (vnpIDecode n v).1
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, hlt, ↓reduceDIte]; rw [hr] at h22
    exact vnpIDecode_vertex ((mem_vnpIVertList_iff n true _ _).mpr ⟨hn, (σ _).isLt, by simpa [vnpILen] using h22⟩)
private theorem vnpIMap_hom_and_inj (n : Nat) (hn : 0 < n) {σ : Fin n → Fin n} (hbij : Function.Bijective σ) :
    isUGraphHomB (vnpIG n) (vnpIH n) (vnpIMap n hn σ) = true ∧ Function.Injective (vnpIMap n hn σ) := by
  constructor
  · dsimp only [isUGraphHomB]; rw [List.all_eq_true]; intro ⟨u, v⟩ he
    have hadj := (vnpIG_adj_iff n u v).mp ((UGraph.adj_eq_true_iff (vnpIG n) u v).mpr (Or.inl he))
    change (vnpIH n).adj (vnpIMap n hn σ u) (vnpIMap n hn σ v) = true
    rw [vnpIH_adj_iff, vnpIMap_decode hn σ u, vnpIMap_decode hn σ v]
    have hstep : ∀ a b : Bool × Nat × Nat, vnpIAdjB false n a b = true →
        vnpIAdjB true n (vnpIMapRaw n σ a) (vnpIMapRaw n σ b) = true := by
      rintro ⟨ar, ai, ap⟩ ⟨br, bi, bp⟩ hab
      simp only [vnpIAdjB, vnpIMapRaw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab ⊢
      rcases hab with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ | ⟨⟨h1, h2⟩, hc⟩
      · left; simp [h1, h2, h3, h4]
      · subst h1 h2; right; cases ar
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨⟨trivial, trivial⟩, hc⟩
        · simp only [↓reduceIte]; split_ifs <;> simp_all [vnpILen]
    rcases hadj with h | h <;> [left; right] <;> exact hstep _ _ h
  · intro u v huv; have hd := congrArg (vnpIDecode n) huv
    rw [vnpIMap_decode hn σ u, vnpIMap_decode hn σ v] at hd
    have hu_lt := ((mem_vnpIVertList_iff n _ _ _).mp (vnpIDecode_mem n u)).2.1
    have hv_lt := ((mem_vnpIVertList_iff n _ _ _).mp (vnpIDecode_mem n v)).2.1; dsimp only [vnpIMapRaw] at hd
    cases hu : (vnpIDecode n u).1 <;> cases hv : (vnpIDecode n v).1 <;>
      simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hd
    · exact vnpIVertex_inj_decode hd
    · exact absurd (hu.symm.trans (Prod.ext_iff.mp hd).1) Bool.false_ne_true
    · exact absurd ((Prod.ext_iff.mp hd).1.trans hv).symm Bool.false_ne_true
    · simp only [hu_lt, hv_lt, ↓reduceDIte, Prod.mk.injEq, true_and] at hd
      exact vnpIVertex_inj_decode (Prod.ext (hu.trans hv.symm)
        (Prod.ext (congrArg Fin.val (hbij.1 (Fin.ext hd.1))) hd.2))
private theorem vnpI_rigidity (n : Nat) (hn : 0 < n) {φ : Fin (vnpIG n).numV → Fin (vnpIH n).numV}
    (hhom : isUGraphHomB (vnpIG n) (vnpIH n) φ = true) (hinj : Function.Injective φ) :
    ∃ σ : Fin n → Fin n, Function.Bijective σ ∧ φ = vnpIMap n hn σ := by
  rw [isUGraphHomB, List.all_eq_true] at hhom
  have hadj_hom : ∀ a b : Fin (vnpINumV n), (vnpIG n).adj a b = true → (vnpIH n).adj (φ a) (φ b) = true :=
    fun a b hab => by
      rcases (UGraph.adj_eq_true_iff (vnpIG n) a b).mp hab with h | h
      · exact hhom (a, b) h
      · rw [UGraph.adj_symm]; exact hhom (b, a) h
  have hrig_side : ∀ (rb : Bool) (idx : Nat) (hidx : idx < n), ∃ j : Fin n, ∀ pos ≤ vnpILen n rb idx,
        φ (vnpIVertex n hn rb idx pos) = vnpIVertex n hn rb j.1 pos ∧ (rb = false → j.1 = idx) := fun rb idx hidx => by
    let len := vnpILen n rb idx; let c : Fin (len + 1) → Fin (vnpINumV n) := fun q => vnpIVertex n hn rb idx q.1
    let w := vnpIVertex n hn (!rb) idx 1; let w0 := vnpIVertex n hn (!rb) idx 0
    have hL3 : 3 ≤ len := by unfold len vnpILen; split_ifs <;> omega
    have hLodd : len % 2 = 1 := by unfold len vnpILen; split_ifs <;> omega
    have hc_mem : ∀ q : Fin (len + 1), (rb, idx, q.1) ∈ vnpIVertList n :=
      fun q => (mem_vnpIVertList_iff n rb idx q.1).mpr ⟨hn, hidx, q.isLt⟩
    have hlen_o : 3 ≤ vnpILen n (!rb) idx := by unfold vnpILen; split_ifs <;> omega
    have hw_mem : (!rb, idx, 1) ∈ vnpIVertList n := (mem_vnpIVertList_iff n (!rb) idx 1).mpr ⟨hn, hidx, by omega⟩
    have hw0_mem : (!rb, idx, 0) ∈ vnpIVertList n := (mem_vnpIVertList_iff n (!rb) idx 0).mpr ⟨hn, hidx, by omega⟩
    have hci : Function.Injective c := fun q1 q2 heq => Fin.ext (by
      have hd := congrArg (vnpIDecode n) heq; rw [vnpIDecode_vertex (hc_mem q1), vnpIDecode_vertex (hc_mem q2)] at hd
      exact (Prod.ext_iff.mp (Prod.ext_iff.mp hd).2).2)
    have hdiff : ∀ {m1 m2 : Fin (vnpINumV n)} {p1 p2}, vnpIDecode n m1 = (rb, idx, p1) →
        vnpIDecode n m2 = (!rb, idx, p2) → m2 ≠ m1 := fun hm1 hm2 heq => by
      have := hm2.symm.trans ((congrArg (vnpIDecode n) heq).trans hm1); cases rb <;> simp at this
    have hce : ∀ q : Fin len, (vnpIG n).adj (c ⟨q.1, by omega⟩)
          (c ⟨(q.1 + 1) % len, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) = true := fun q => by
      rw [vnpIG_adj_iff, vnpIDecode_vertex (hc_mem _), vnpIDecode_vertex (hc_mem _)]
      left; simp [vnpIAdjB, len, q.isLt]
    have hsp : (vnpIG n).adj (c ⟨0, by omega⟩) (c ⟨len, Nat.lt_succ_self len⟩) = true := by
      rw [vnpIG_adj_iff, vnpIDecode_vertex (hc_mem _), vnpIDecode_vertex (hc_mem _)]; left; simp [vnpIAdjB, len]
    have hwa : (vnpIG n).adj (c ⟨1, by omega⟩) w = true := by
      rw [vnpIG_adj_iff, vnpIDecode_vertex (hc_mem _), vnpIDecode_vertex hw_mem]; cases rb <;> simp [vnpIAdjB]
    have hww0 : (vnpIG n).adj w w0 = true := by
      rw [vnpIG_adj_iff, vnpIDecode_vertex hw_mem, vnpIDecode_vertex hw0_mem]
      right; simp [vnpIAdjB, (by omega : 0 < vnpILen n (!rb) idx),
        Nat.mod_eq_of_lt (by omega : 1 < vnpILen n (!rb) idx)]
    have hnot_leaf : ∀ cid' len', (vnpIHSpec n hn).cycleInfo (φ w) = some (cid', len', len') → False :=
      fun cid' len' hno => by
        have huniq := ((vnpIHSpec n hn).nonCore_spec (φ w) cid' len' len' hno).2.2.2.2.2.2.1 rfl
        have h1 := huniq _ (by rw [UGraph.adj_symm]; exact hadj_hom _ _ hwa)
        exact hdiff (vnpIDecode_vertex (hc_mem _)) (vnpIDecode_vertex hw0_mem)
          (hinj ((huniq _ (hadj_hom _ _ hww0)).trans h1.symm))
    obtain ⟨cid, ⟨z, hz⟩, _, _, hck, hci_eq⟩ := bipartite_spikedCycle_rigidity (vnpIHSpec n hn)
      hL3 hLodd (fun q => φ (c q)) (fun _ _ h => hci (hinj h)) (fun q => hadj_hom _ _ (hce q))
      (hadj_hom _ _ hsp) (φ w) (hadj_hom _ _ hwa)
      (fun q h => hdiff (vnpIDecode_vertex (hc_mem q)) (vnpIDecode_vertex hw_mem) (hinj h)) hnot_leaf
    dsimp only [vnpIHSpec] at hz; by_cases h1 : (vnpIDecode n z).2.2 = 1; · simp [h1] at hz
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hz; rcases hz with ⟨rfl, hlen_eq, _⟩
      obtain ⟨_, hiz, _⟩ := (mem_vnpIVertList_iff n _ _ _).mp (vnpIDecode_mem n z)
      have hiz' : (vnpIDecode n z).2.1 < n := hiz
      obtain ⟨hdiv, hrb_eq⟩ := vnpI_cid_unpack (vnpIDecode n z).1 (vnpIDecode n z).2.1
      have hside : (vnpIDecode n z).1 = rb ∧ (rb = false → (vnpIDecode n z).2.1 = idx) := by
        dsimp only [len, vnpILen] at hlen_eq
        cases hzr : (vnpIDecode n z).1 <;> cases hrb : rb <;> simp [hzr, hrb] at hlen_eq ⊢ <;> omega
      dsimp only [vnpIHSpec] at hck hci_eq; rw [hdiv, hrb_eq, hside.1] at hck hci_eq
      refine ⟨⟨(vnpIDecode n z).2.1, hiz'⟩, fun pos hpos => ⟨?_, hside.2⟩⟩
      by_cases hlast : pos = len; subst hlast; exact hck; exact hci_eq ⟨pos, by omega⟩
  choose σf hσf using fun i : Fin n => hrig_side true i.1 i.isLt
  have hbij : Function.Bijective σf := by
    rw [Fintype.bijective_iff_injective_and_card σf]; refine ⟨fun i1 i2 heq => ?_, rfl⟩
    have h1 := (hσf i1 1 (by simp [vnpILen])).1; have h2 := (hσf i2 1 (by simp [vnpILen])).1; rw [heq] at h1
    have hd := congrArg (vnpIDecode n) (hinj (h1.trans h2.symm))
    rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n true i1.1 1).mpr ⟨hn, i1.isLt, by simp [vnpILen]⟩),
      vnpIDecode_vertex ((mem_vnpIVertList_iff n true i2.1 1).mpr ⟨hn, i2.isLt, by simp [vnpILen]⟩)] at hd
    exact Fin.ext (Prod.ext_iff.mp (Prod.ext_iff.mp hd).2).1
  refine ⟨σf, hbij, funext fun v => ?_⟩
  have hmem := (mem_vnpIVertList_iff n _ _ _).mp (vnpIDecode_mem n v); have hlt_v := hmem.2.1
  have hveq : v = vnpIVertex n hn (vnpIDecode n v).1 (vnpIDecode n v).2.1 (vnpIDecode n v).2.2 :=
    vnpIVertex_inj_decode (vnpIDecode_vertex (vnpIDecode_mem n v)).symm
  dsimp only [vnpIMap]; cases hr : (vnpIDecode n v).1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨j, hj⟩ := hrig_side false (vnpIDecode n v).2.1 hlt_v
    have hpos : (vnpIDecode n v).2.2 ≤ vnpILen n false (vnpIDecode n v).2.1 :=
      Nat.lt_succ_iff.mp (by rw [← hr]; exact hmem.2.2)
    have he := hj _ hpos; rw [he.2 rfl] at he
    have hv_eq2 : vnpIVertex n hn false (vnpIDecode n v).2.1 (vnpIDecode n v).2.2 = v := vnpIVertex_inj_decode (by
      rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n false (vnpIDecode n v).2.1
        (vnpIDecode n v).2.2).mpr ⟨hn, hlt_v, Nat.lt_succ_of_le hpos⟩), ← hr])
    conv_lhs => rw [hveq, hr]
    exact he.1.trans hv_eq2
  · simp only [↓reduceIte, hlt_v, ↓reduceDIte]
    have hpos : (vnpIDecode n v).2.2 ≤ vnpILen n true (vnpIDecode n v).2.1 :=
      Nat.lt_succ_iff.mp (by rw [← hr]; exact hmem.2.2)
    conv_lhs => rw [hveq, hr]
    exact (hσf ⟨(vnpIDecode n v).2.1, hlt_v⟩ _ hpos).1
private def vnpIScaffEdges (n : Nat) : List (Fin (vnpINumV n) × Fin (vnpINumV n)) :=
  (vnpIScaffPairs n).map fun p => (vnpIEnum n p.1, vnpIEnum n p.2)
private def vnpIScaffProd (S : Type) [CommRing S] (n : Nat) (y : Fin (vnpINumV n * vnpINumV n) → S) : S :=
  ((vnpIScaffEdges n).map fun e => y (uEdgeVar (vnpINumV n) e.1 e.2)).prod
private theorem vnpI_hom_monomial_factor {S : Type} [CommRing S] (n : Nat) (hn : 0 < n)
    {σ : Fin n → Fin n} (hbij : Function.Bijective σ) (y : Fin (vnpINumV n * vnpINumV n) → S) :
    uHomMonomial (vnpIG n) (vnpIMap n hn σ) y = vnpIScaffProd S n y * ((List.finRange n).map fun i =>
      y (uEdgeVar (vnpINumV n) (vnpIVertex n hn false i.1 1) (vnpIVertex n hn true (σ i).1 1))).prod := by
  have hcyc_t : ∀ r i p, p ∈ vnpICycEdges n r i → p.1.1.1 = r ∧ p.1.1.2.1 = i.1 ∧
      p.2.1.1 = r ∧ p.2.1.2.1 = i.1 := fun r i ⟨⟨⟨r1, i1, q1⟩, _⟩, ⟨⟨r2, i2, q2⟩, _⟩⟩ hp => by
    dsimp only [vnpICycEdges] at hp
    simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq, Subtype.ext_iff] at hp
    rcases hp with ⟨⟨rfl, rfl, _⟩, ⟨rfl, rfl, _⟩⟩ | ⟨_, ⟨rfl, rfl, _⟩, ⟨rfl, rfl, _⟩⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hL_eq : ((List.finRange n).flatMap (vnpICycEdges n false) |>.map fun p =>
      y (uEdgeVar (vnpINumV n) (vnpIMap n hn σ (vnpIEnum n p.1)) (vnpIMap n hn σ (vnpIEnum n p.2)))).prod =
      ((List.finRange n).flatMap (vnpICycEdges n false) |>.map fun p =>
        y (uEdgeVar (vnpINumV n) (vnpIEnum n p.1) (vnpIEnum n p.2))).prod := by
    congr 1; refine List.map_congr_left fun p hp => ?_
    obtain ⟨i, hpi⟩ := List.mem_flatMap.mp hp; obtain ⟨h1, _, h3, _⟩ := hcyc_t false i p hpi.2
    have hmap0 : ∀ q : { v : Bool × Nat × Nat // v ∈ vnpIVertList n },
        q.1.1 = false → vnpIMap n hn σ (vnpIEnum n q) = vnpIEnum n q := fun q hq => by
      dsimp only [vnpIMap]; rw [show (vnpIDecode n (vnpIEnum n q)).1 = false by simp [vnpIDecode, hq]]; simp
    rw [hmap0 p.1 h1, hmap0 p.2 h3]
  have hR_eq : ((List.finRange n).flatMap (vnpICycEdges n true) |>.map fun p =>
      y (uEdgeVar (vnpINumV n) (vnpIMap n hn σ (vnpIEnum n p.1)) (vnpIMap n hn σ (vnpIEnum n p.2)))).prod =
      ((List.finRange n).flatMap (vnpICycEdges n true) |>.map fun p =>
        y (uEdgeVar (vnpINumV n) (vnpIEnum n p.1) (vnpIEnum n p.2))).prod := by
    rw [list_prod_flatMap, list_prod_flatMap]
    let f : Fin n → S := fun i =>
      y (uEdgeVar (vnpINumV n) (vnpIVertex n hn true i.1 0) (vnpIVertex n hn true i.1 (2 * n + 3))) *
        ((List.finRange (2 * n + 3)).map fun q => y (uEdgeVar (vnpINumV n) (vnpIVertex n hn true i.1 q.1)
          (vnpIVertex n hn true i.1 ((q.1 + 1) % (2 * n + 3))))).prod
    have hmapT : ∀ (i : Fin n) q (hq : (true, i.1, q) ∈ vnpIVertList n),
        vnpIMap n hn σ (vnpIEnum n ⟨(true, i.1, q), hq⟩) = vnpIVertex n hn true (σ i).1 q := fun i q hq => by
      refine vnpIVertex_inj_decode ?_
      rw [vnpIMap_decode hn σ, vnpIDecode_vertex ((mem_vnpIVertList_iff n true _ q).mpr
        ⟨hn, (σ i).isLt, by simpa [vnpILen] using ((mem_vnpIVertList_iff n true i.1 q).mp hq).2.2⟩)]
      simp [vnpIDecode, vnpIMapRaw, i.isLt]
    have hev : ∀ (r : Bool) (i : Fin n) (fn : Fin n → Fin n),
        (∀ (i' : Fin n) q (hq : (true, i'.1, q) ∈ vnpIVertList n),
          (if r then vnpIMap n hn σ else id) (vnpIEnum n ⟨(true, i'.1, q), hq⟩) =
            vnpIVertex n hn true (fn i').1 q) →
        ((vnpICycEdges n true i).map fun p => y (uEdgeVar (vnpINumV n)
          ((if r then vnpIMap n hn σ else id) (vnpIEnum n p.1))
          ((if r then vnpIMap n hn σ else id) (vnpIEnum n p.2)))).prod = f (fn i) := fun r i fn hfn => by
      rw [show ((vnpICycEdges n true i).map fun p => y (uEdgeVar (vnpINumV n)
            ((if r then vnpIMap n hn σ else id) (vnpIEnum n p.1))
            ((if r then vnpIMap n hn σ else id) (vnpIEnum n p.2)))) =
          (vnpICycEdges n true i).map fun p => y (uEdgeVar (vnpINumV n)
            (vnpIVertex n hn true (fn i).1 p.1.1.2.2) (vnpIVertex n hn true (fn i).1 p.2.1.2.2)) from
        List.map_congr_left fun p hp => by
          obtain ⟨h1, h2, h3, h4⟩ := hcyc_t true i p hp
          rcases p with ⟨⟨⟨r1, i1, q1⟩, hq1⟩, ⟨⟨r2, i2, q2⟩, hq2⟩⟩; dsimp only at h1 h2 h3 h4; subst h1 h2 h3 h4
          dsimp only; rw [hfn i q1 hq1, hfn i q2 hq2]]
      dsimp only [vnpICycEdges, f, vnpILen, ↓reduceIte]; simp [List.map_map, Function.comp_def]
    exact (congrArg List.prod (List.map_congr_left fun i _ =>
        hev true i σ fun i' q hq => by simp [hmapT i' q hq])).trans
      ((list_prod_finRange_bij hbij f).trans (congrArg List.prod (List.map_congr_left fun i _ =>
        hev false i id fun i' q hq => by simp [vnpIVertex, hq])).symm)
  unfold uHomMonomial vnpIScaffProd vnpIScaffEdges; dsimp only [vnpIG]
  rw [List.map_append, List.map_append, List.prod_append, mul_comm]; congr 1
  · unfold vnpIScaffPairs
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.prod_append,
      List.map_map, Function.comp_def]; rw [hL_eq, hR_eq]
  · simp only [vnpIGCorePairs, List.map_map, Function.comp_def]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    have hL : vnpIMap n hn σ (vnpIEnum n ⟨(false, i.1, 1), (mem_vnpIVertList_iff n false i.1 1).mpr
        ⟨hn, i.isLt, by simp [vnpILen]⟩⟩) = vnpIVertex n hn false i.1 1 := vnpIVertex_inj_decode (by
      rw [vnpIMap_decode hn σ, vnpIDecode_vertex ((mem_vnpIVertList_iff n false i.1 1).mpr
        ⟨hn, i.isLt, by simp [vnpILen]⟩)]; simp [vnpIDecode, vnpIMapRaw])
    have hR : vnpIMap n hn σ (vnpIEnum n ⟨(true, i.1, 1), (mem_vnpIVertList_iff n true i.1 1).mpr
        ⟨hn, i.isLt, by simp [vnpILen]⟩⟩) = vnpIVertex n hn true (σ i).1 1 := vnpIVertex_inj_decode (by
      rw [vnpIMap_decode hn σ, vnpIDecode_vertex ((mem_vnpIVertList_iff n true (σ i).1 1).mpr
        ⟨hn, (σ i).isLt, by simp [vnpILen]⟩)]; simp [vnpIDecode, vnpIMapRaw, i.isLt])
    rw [hL, hR]
private theorem vnpI_eval_eq_scaff_mul_perm {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) (n : Nat)
    (y : Fin (vnpINumV n * vnpINumV n) → S) : injHomPoly S (vnpIG n) (vnpIH n) y =
      vnpIScaffProd S n y * (permanentFamily R).evalHom ι n (fun k => if hn : 0 < n then
        y (uEdgeVar (vnpINumV n) (vnpIVertex n hn false (k.1 / n) 1) (vnpIVertex n hn true (k.1 % n) 1)) else 0) := by
  by_cases hn : 0 < n
  · have hext : Function.Injective (vnpIMap n hn) := fun σ₁ σ₂ heq => funext fun i => by
      have h1 := congrArg (vnpIDecode n) (congrFun heq (vnpIVertex n hn true i.1 1))
      rw [vnpIMap_decode hn σ₁, vnpIMap_decode hn σ₂,
        vnpIDecode_vertex ((mem_vnpIVertList_iff n true i.1 1).mpr ⟨hn, i.isLt, by simp [vnpILen]⟩)] at h1
      simp only [vnpIMapRaw, ↓reduceIte, i.isLt, ↓reduceDIte, Prod.mk.injEq, true_and] at h1; exact Fin.ext h1.1
    have hperm : (injHomList (vnpIG n) (vnpIH n)).Perm ((allPermFns n).map (vnpIMap n hn)) := by
      refine (List.perm_ext_iff_of_nodup (mem_injHomList_iff _ _ fun _ => vnpIVertex n hn false 0 0).2
        ((mem_allPermFns_iff_bijective (fun i => i)).2.map hext)).mpr fun φ => ?_
      rw [(mem_injHomList_iff _ _ φ).1, List.mem_map]
      exact ⟨fun ⟨h, hi⟩ => let ⟨σ, hb, hφ⟩ := vnpI_rigidity n hn h hi
          ⟨σ, (mem_allPermFns_iff_bijective σ).1.mpr hb, hφ.symm⟩,
        fun ⟨σ, hm, hφ⟩ => hφ ▸ vnpIMap_hom_and_inj n hn ((mem_allPermFns_iff_bijective σ).1.mp hm)⟩
    dsimp only [injHomPoly, permanentFamily]
    have hsum1 : ((injHomList (vnpIG n) (vnpIH n)).map fun φ => uHomMonomial (vnpIG n) φ y).sum =
        ((allPermFns n).map fun σ => uHomMonomial (vnpIG n) (vnpIMap n hn σ) y).sum :=
      (list_sum_perm_eq hperm _).trans (congrArg List.sum (by rw [List.map_map]; rfl))
    have hcongr : ((allPermFns n).map fun σ => uHomMonomial (vnpIG n) (vnpIMap n hn σ) y) =
        ((allPermFns n).map fun σ => vnpIScaffProd S n y * ((List.finRange n).map fun i => if hn : 0 < n then
          y (uEdgeVar (vnpINumV n) (vnpIVertex n hn false ((matEntryIdx n i (σ i)).1 / n) 1)
            (vnpIVertex n hn true ((matEntryIdx n i (σ i)).1 % n) 1)) else 0).prod) := by
      refine List.map_congr_left fun σ hσ => ?_
      rw [vnpI_hom_monomial_factor n hn ((mem_allPermFns_iff_bijective σ).1.mp hσ) y]
      congr 1; congr 1; refine List.map_congr_left fun i _ => ?_
      obtain ⟨hdiv, hmod⟩ := matEntryIdx_div_mod i (σ i)
      simp only [hn, ↓reduceDIte, hdiv, hmod]
    exact hsum1.trans ((congrArg List.sum hcongr).trans (list_mul_sum _ _ _).symm)
  · have hn0 : n = 0 := by omega
    subst hn0; have hs0 : vnpIScaffEdges 0 = [] := by simp [vnpIScaffEdges, vnpIScaffPairs, List.finRange_zero]
    have hp0 : (permanentFamily R).evalHom ι 0 (fun _ => 0) = 1 := by
      simp [permanentFamily, allPermFns, allFinFns, isSurjBool]
    have hfun0 : (fun k : Fin (0 * 0) => if hn : 0 < 0 then
        y (uEdgeVar (vnpINumV 0) (vnpIVertex 0 hn false (k.1 / 0) 1) (vnpIVertex 0 hn true (k.1 % 0) 1))
        else 0) = fun _ => 0 := funext fun k => Fin.elim0 k
    have hhom0 : injHomList (vnpIG 0) (vnpIH 0) = [fun i => i.elim0] := by
      unfold injHomList allFinFns isInjUGraphHomB isUGraphHomB isInjectiveFinB
      have h1 : (vnpIG 0).edges = [] := by simp [vnpIG, vnpIGCorePairs, vnpIScaffPairs, List.finRange_zero]
      have h2 : vnpINumV 0 = 0 := by simp [vnpIVertList]
      change ((@List.filter (Fin (vnpIG 0).numV → Fin (vnpIH 0).numV) _ [fun i => i.elim0]) = _)
      rw [h1]; simp; intro x1; exact Fin.elim0 (Fin.cast h2 x1)
    have hmain : injHomPoly S (vnpIG 0) (vnpIH 0) y = 1 := by
      unfold injHomPoly; rw [hhom0]; simp [uHomMonomial, vnpIG, vnpIGCorePairs, vnpIScaffPairs, List.finRange_zero]
    have hsc0 : vnpIScaffProd S 0 y = 1 := by unfold vnpIScaffProd; rw [hs0]; simp
    have hp0' : (permanentFamily R).evalHom ι 0 (fun k => if hn : 0 < 0 then
        y (uEdgeVar (vnpINumV 0) (vnpIVertex 0 hn false (k.1 / 0) 1) (vnpIVertex 0 hn true (k.1 % 0) 1))
        else 0) = 1 := (congrArg ((permanentFamily R).evalHom ι 0) hfun0).trans hp0
    exact hmain.trans (by rw [hsc0, hp0', mul_one])
private theorem perm_blockDiag_eq {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S)
    {K n : Nat} (ds : Fin K → S) (B : Fin n → Fin n → S) :
    let M : Fin ((K + n) * (K + n)) → S := fun idx =>
      let r := idx.1 / (K + n); let c := idx.1 % (K + n)
      if hr : r < K then if r = c then ds ⟨r, hr⟩ else 0
      else if c < K then 0
      else if hr2 : r - K < n then if hc2 : c - K < n then B ⟨r - K, hr2⟩ ⟨c - K, hc2⟩ else 0 else 0
    (permanentFamily R).evalHom ι (K + n) M = ((List.finRange K).map ds).prod * (permanentFamily R).evalHom ι n
      fun k => if hn : 0 < n then B ⟨k.1 / n, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.1 % n, Nat.mod_lt _ hn⟩ else 0 := by
  intro M
  let keepsPrefix : (Fin (K + n) → Fin (K + n)) → Bool := fun σ =>
    (List.finRange K).all fun k => decide (σ (Fin.castAdd n k) = Fin.castAdd n k)
  let extPerm (τ : Fin n → Fin n) : Fin (K + n) → Fin (K + n) := fun i =>
    if h : i.1 < K then ⟨i.1, by omega⟩ else ⟨K + (τ ⟨i.1 - K, by omega⟩).1, by omega⟩
  have hext_bij : ∀ {τ}, Function.Bijective τ → Function.Bijective (extPerm τ) := fun {τ} hτ =>
    (Fintype.bijective_iff_injective_and_card (extPerm τ)).mpr ⟨fun a b hab => Fin.ext (by
      have ha' := a.isLt; have hb' := b.isLt; have hv := congrArg Fin.val hab
      by_cases ha : a.1 < K <;> by_cases hb : b.1 < K <;> simp only [extPerm, ha, hb, ↓reduceDIte] at hv
      · exact hv
      · omega
      · omega
      · have hfin := congrArg Fin.val (hτ.1 (Fin.ext (Nat.add_left_cancel hv))); dsimp only at hfin; omega), rfl⟩
  have hext_inj : Function.Injective extPerm := fun τ₁ τ₂ heq => funext fun j => Fin.ext (by
    have h1 := congrArg Fin.val (congrFun heq (Fin.natAdd K j))
    simp only [extPerm, Fin.val_natAdd, Nat.not_lt_of_le (Nat.le_add_right K j.1), ↓reduceDIte,
      Nat.add_sub_cancel_left, Fin.eta] at h1; exact Nat.add_left_cancel h1)
  have hext_keeps : ∀ τ, keepsPrefix (extPerm τ) = true := fun τ => by
    rw [List.all_eq_true]; intro k _; simp [extPerm, Fin.castAdd, k.isLt]
  have hfilt_sum : ((allPermFns (K + n)).map fun σ => ((List.finRange (K + n)).map fun i =>
        M (matEntryIdx (K + n) i (σ i))).prod).sum = (((allPermFns (K + n)).filter keepsPrefix).map fun σ =>
        ((List.finRange (K + n)).map fun i => M (matEntryIdx (K + n) i (σ i))).prod).sum := by
    rw [listSumFilter']; refine congrArg List.sum (List.map_congr_left fun σ _ => ?_); cases hk : keepsPrefix σ
    · rw [ite_false'' Bool.false_ne_true]
      simp only [keepsPrefix, List.all_eq_false, List.mem_finRange, true_and, decide_eq_true_eq] at hk
      obtain ⟨k, hne⟩ := hk; apply List.prod_eq_zero; rw [List.mem_map]
      refine ⟨Fin.castAdd n k, List.mem_finRange _, ?_⟩
      obtain ⟨hd, hm⟩ := matEntryIdx_div_mod (Fin.castAdd n k) (σ (Fin.castAdd n k))
      dsimp only [M]; rw [hd, hm]; simp only [Fin.val_castAdd, k.isLt, ↓reduceDIte]
      exact ite_false'' fun heq => hne (Fin.ext heq.symm)
    · rw [ite_true'' rfl]
  have hperm_filt : ((allPermFns (K + n)).filter keepsPrefix).Perm ((allPermFns n).map extPerm) := by
    refine (List.perm_ext_iff_of_nodup ((mem_allPermFns_iff_bijective (fun i => i)).2.filter _)
      ((mem_allPermFns_iff_bijective (fun i => i)).2.map hext_inj)).mpr fun σ => ?_
    rw [List.mem_filter, (mem_allPermFns_iff_bijective σ).1, List.mem_map]; constructor
    · rintro ⟨hbij, hk⟩
      simp only [keepsPrefix, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hk
      have hge_K : ∀ j : Fin n, K ≤ (σ (Fin.natAdd K j)).1 := fun j => by
        by_contra hlt
        have heq := hbij.1 ((hk ⟨(σ (Fin.natAdd K j)).1, by omega⟩).trans
          (Fin.ext rfl : Fin.castAdd n ⟨(σ (Fin.natAdd K j)).1, by omega⟩ = σ (Fin.natAdd K j)))
        have hval := congrArg Fin.val heq; change (σ (Fin.natAdd K j)).1 = K + j.1 at hval; omega
      let τ : Fin n → Fin n := fun j => ⟨(σ (Fin.natAdd K j)).1 - K, by have := hge_K j; omega⟩
      have hτ_bij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr ⟨fun j1 j2 heq => by
        have hval := congrArg Fin.val heq; simp only [τ] at hval
        have hσeq := hbij.1 (Fin.ext (by have := hge_K j1; have := hge_K j2; omega :
          (σ (Fin.natAdd K j1)).1 = (σ (Fin.natAdd K j2)).1))
        exact Fin.ext (by have := congrArg Fin.val hσeq; simp [Fin.natAdd] at this; exact this), rfl⟩
      refine ⟨τ, (mem_allPermFns_iff_bijective τ).1.mpr hτ_bij, funext fun i => Fin.ext ?_⟩
      dsimp only [extPerm, τ]; split_ifs with hi
      · exact (congrArg Fin.val (hk ⟨i.1, hi⟩)).symm
      · have := hge_K ⟨i.1 - K, by omega⟩
        simp only [Fin.natAdd, show K + (i.1 - K) = i.1 by omega, Fin.eta] at this ⊢; omega
    · rintro ⟨τ, hτ, rfl⟩; exact ⟨hext_bij ((mem_allPermFns_iff_bijective τ).1.mp hτ), hext_keeps τ⟩
  have hfin_split : List.finRange (K + n) =
      (List.finRange K).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd K) := List.ext_getElem (by simp)
    fun t ht1 _ => by
      simp only [List.length_finRange] at ht1
      simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange, List.getElem_map]
      split_ifs; rfl; exact Fin.ext (by simp [Fin.natAdd]; omega)
  dsimp only [permanentFamily]; rw [hfilt_sum, list_sum_perm_eq hperm_filt, List.map_map]; simp only [Function.comp_def]
  have hmap_ext : ((allPermFns n).map fun τ =>
        ((List.finRange (K + n)).map fun i => M (matEntryIdx (K + n) i (extPerm τ i))).prod) =
      ((allPermFns n).map fun τ => ((List.finRange K).map ds).prod * ((List.finRange n).map fun i => if hn : 0 < n then
        B ⟨(matEntryIdx n i (τ i)).1 / n, Nat.div_lt_of_lt_mul (matEntryIdx n i (τ i)).isLt⟩
          ⟨(matEntryIdx n i (τ i)).1 % n, Nat.mod_lt _ hn⟩ else 0).prod) :=
    List.map_congr_left fun τ _ => by
      rw [hfin_split, List.map_append, List.prod_append, List.map_map, List.map_map]; congr 1
      · exact congrArg List.prod (List.map_congr_left fun k _ => by
          obtain ⟨hd, hm⟩ := matEntryIdx_div_mod (Fin.castAdd n k) (Fin.castAdd n k)
          dsimp only [Function.comp_def]; rw [show extPerm τ (Fin.castAdd n k) = Fin.castAdd n k by
            simp [extPerm, Fin.castAdd, k.isLt]]; dsimp only [M]; rw [hd, hm]
          simp only [Fin.val_castAdd, k.isLt, ↓reduceDIte, ↓reduceIte])
      · exact congrArg List.prod (List.map_congr_left fun i _ => by
          have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
          obtain ⟨hd1, hm1⟩ := matEntryIdx_div_mod (Fin.natAdd K i) (extPerm τ (Fin.natAdd K i))
          have hm1' : (extPerm τ (Fin.natAdd K i)).1 = K + (τ i).1 := by
            dsimp [extPerm, Fin.natAdd]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
            simp only [Nat.add_sub_cancel_left, Fin.eta]
          obtain ⟨hd2, hm2⟩ := matEntryIdx_div_mod i (τ i)
          rw [dite_eq_left_of_eq_true (eq_true hn0)]; dsimp only [Function.comp_def, M]; rw [hd1, hm1, hm1']
          simp only [Fin.val_natAdd, Nat.not_lt_of_le (Nat.le_add_right K i.1),
            Nat.not_lt_of_le (Nat.le_add_right K (τ i).1), ↓reduceDIte, Nat.add_sub_cancel_left, i.isLt, (τ i).isLt]
          exact congrArg₂ B (Fin.ext hd2.symm) (Fin.ext hm2.symm))
  rw [hmap_ext]; exact (list_mul_sum _ _ _).symm
/-- **Undirected `VNP` Family `clv18VNPIHFamily R` (`f_{G_n, H_n, IH}`, Theorem 25):** -/
def clv18VNPIHFamily (R : Type) [CommRing R] : PolyFamily R := injHomPolyFamily R vnpIG vnpIH
private theorem vnpI_vert_len_le (n : Nat) : vnpINumV n ≤ 2 * n * (2 * n + 4) := by
  have hsum_le : ∀ (xs : List Nat) (M : Nat), (∀ i ∈ xs, i ≤ M) → xs.sum ≤ xs.length * M := fun xs M h => by
    induction xs with | nil => simp | cons a as ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]; rw [Nat.add_comm _ M]
      exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  unfold vnpINumV vnpIVertList; split_ifs with hn
  · subst hn; simp
  · rw [List.length_flatMap]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hb : ∀ r : Bool, ((List.range n).flatMap fun idx =>
        (List.range (vnpILen n r idx + 1)).map fun pos => (r, idx, pos)).length ≤ n * (2 * n + 4) := fun r => by
      rw [List.length_flatMap]; have h1 := hsum_le ((List.range n).map fun idx =>
          ((List.range (vnpILen n r idx + 1)).map fun pos => (r, idx, pos)).length) (2 * n + 4) fun _ hm => by
        rw [List.mem_map] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [List.mem_range] at hi; simp [vnpILen]; split_ifs <;> omega
      simpa using h1
    exact (Nat.add_le_add (hb false) (hb true)).trans (le_of_eq (by ring))
/-- **Mutual `p`-Projection Equivalence `clv18VNPIHFamily R ≡_p permanentFamily R` (Theorem 25):**
Over every commutative ring `[CommRing R]`, `clv18VNPIHFamily R` and `permanentFamily R` are
mutually `p`-reducible (`IsPPolyEquiv`). -/
theorem clv18_vnp_ih_equiv_perm (R : Type) [CommRing R] : IsPPolyEquiv R (clv18VNPIHFamily R) (permanentFamily R) := by
  constructor
  · let scaffAtoms (n : Nat) : List (PProjAtom R ((clv18VNPIHFamily R).numVars n)) :=
      (vnpIScaffEdges n).map fun e => .var (uEdgeVar (vnpINumV n) e.1 e.2)
    let m (n : Nat) : Nat := (scaffAtoms n).length + n
    let σ (n : Nat) (idx : Fin ((permanentFamily R).numVars (m n))) : PProjAtom R ((clv18VNPIHFamily R).numVars n) :=
      let K := (scaffAtoms n).length; let r := idx.1 / (K + n); let c := idx.1 % (K + n)
      if hr : r < K then if r = c then (scaffAtoms n).getD r (.const 0) else .const 0
      else if c < K then .const 0 else if hn : 0 < n then
        if hr2 : r - K < n then if hc2 : c - K < n then
          .var (uEdgeVar (vnpINumV n) (vnpIVertex n hn false (r - K) 1) (vnpIVertex n hn true (c - K) 1))
        else .const 0 else .const 0 else .const 0
    refine ⟨m, σ, ?_, fun {S} _ ι n y => ?_⟩
    · have hlen_scaff : ∀ n, (scaffAtoms n).length ≤ 2 * n * (2 * n + 5) := fun n => by
        dsimp only [scaffAtoms, vnpIScaffEdges, vnpIScaffPairs]
        rw [List.length_map, List.length_map, List.length_flatMap]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have hb : ∀ r : Bool, ((List.finRange n).flatMap (vnpICycEdges n r)).length ≤ n * (2 * n + 5) := fun r => by
          rw [List.length_flatMap]
          have hs : ∀ (xs : List (Fin n)), (xs.map fun i => (vnpICycEdges n r i).length).sum ≤
              xs.length * (2 * n + 5) := fun xs => by
            induction xs with | nil => simp | cons a as ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
              have hla : (vnpICycEdges n r a).length ≤ 2 * n + 5 := by
                dsimp only [vnpICycEdges]; rw [List.length_cons, List.length_map, List.length_finRange]
                unfold vnpILen; split_ifs <;> omega
              nlinarith
          simpa using hs (List.finRange n)
        exact (Nat.add_le_add (hb false) (hb true)).trans (le_of_eq (by ring))
      refine ⟨16, 2, fun n => ?_⟩; have h1 := hlen_scaff n; dsimp only [m]; nlinarith
    · let K := (scaffAtoms n).length; let ds : Fin K → S := fun k => ((scaffAtoms n).getD k.1 (.const 0)).eval ι y
      let B : Fin n → Fin n → S := fun i j =>
        if hn : 0 < n then y (uEdgeVar (vnpINumV n) (vnpIVertex n hn false i.1 1) (vnpIVertex n hn true j.1 1)) else 0
      have hds_prod : ((List.finRange K).map ds).prod = vnpIScaffProd S n y := by
        have hof : ((List.finRange K).map ds) = (scaffAtoms n).map (PProjAtom.eval ι y) :=
          List.ext_getElem (by simp [K]) fun t ht1 _ => by
            have ht' : t < (scaffAtoms n).length := by simpa [K] using ht1
            simp [ds, List.getD_eq_getElem?_getD, ht']
        rw [hof]; dsimp only [scaffAtoms, vnpIScaffProd]; exact congrArg List.prod (by rw [List.map_map]; rfl)
      have hmat : (fun idx : Fin ((permanentFamily R).numVars (m n)) => (σ n idx).eval ι y) =
          fun idx : Fin ((K + n) * (K + n)) =>
            let r := idx.1 / (K + n); let c := idx.1 % (K + n)
            if hr : r < K then if r = c then ds ⟨r, hr⟩ else 0 else if c < K then 0
            else if hr2 : r - K < n then if hc2 : c - K < n then B ⟨r - K, hr2⟩ ⟨c - K, hc2⟩ else 0 else 0 :=
        funext fun idx => by dsimp only [σ, ds, B]; split_ifs <;> first | rfl | simp [PProjAtom.eval]
      change (permanentFamily R).evalHom ι (K + n) _ = _
      rw [hmat, perm_blockDiag_eq ι ds B, hds_prod]; dsimp only [clv18VNPIHFamily, injHomPolyFamily]
      rw [vnpI_eval_eq_scaff_mul_perm ι n y]; congr 1; congr 1; funext k; dsimp only [B]; split_ifs <;> simp
  · classical
    let σ (n : Nat) (e : Fin ((clv18VNPIHFamily R).numVars n)) : PProjAtom R ((permanentFamily R).numVars n) :=
      if hn : 0 < n then
        if he : ∃ (i j : Fin n), e = uEdgeVar (vnpINumV n) (vnpIVertex n hn false i.1 1) (vnpIVertex n hn true j.1 1)
        then .var (matEntryIdx n he.choose he.choose_spec.choose)
        else if hs : ∃ p ∈ vnpIScaffEdges n, e = uEdgeVar (vnpINumV n) p.1 p.2 then .const 1 else .const 0
      else .const 0
    refine ⟨id, σ, ⟨1, 1, fun _ => by simp⟩, fun {S} _ ι n x => ?_⟩
    dsimp only [clv18VNPIHFamily, injHomPolyFamily]
    change injHomPoly S (vnpIG n) (vnpIH n) (fun j => (σ n j).eval ι x) = (permanentFamily R).evalHom ι n x
    rw [vnpI_eval_eq_scaff_mul_perm ι n (fun j => (σ n j).eval ι x)]; by_cases hn : 0 < n
    · have hu_core_inj : ∀ {i₁ j₁ i₂ j₂ : Fin n},
          uEdgeVar (vnpINumV n) (vnpIVertex n hn false i₁.1 1) (vnpIVertex n hn true j₁.1 1) =
          uEdgeVar (vnpINumV n) (vnpIVertex n hn false i₂.1 1) (vnpIVertex n hn true j₂.1 1) → i₁ = i₂ ∧ j₁ = j₂ :=
        fun {i₁ j₁ i₂ j₂} h => by
          rw [uEdgeVar_eq_iff] at h
          have hi_mem : ∀ r (i : Fin n), (r, i.1, 1) ∈ vnpIVertList n := fun r i =>
            (mem_vnpIVertList_iff n r i.1 1).mpr ⟨hn, i.isLt, by unfold vnpILen; split_ifs <;> omega⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hd1 := congrArg (vnpIDecode n) h1; have hd2 := congrArg (vnpIDecode n) h2
            rw [vnpIDecode_vertex (hi_mem false i₁), vnpIDecode_vertex (hi_mem false i₂)] at hd1
            rw [vnpIDecode_vertex (hi_mem true j₁), vnpIDecode_vertex (hi_mem true j₂)] at hd2
            exact ⟨Fin.ext (Prod.ext_iff.mp (Prod.ext_iff.mp hd1).2).1,
              Fin.ext (Prod.ext_iff.mp (Prod.ext_iff.mp hd2).2).1⟩
          · exfalso; have hd1 := congrArg (vnpIDecode n) h1
            rw [vnpIDecode_vertex (hi_mem false i₁), vnpIDecode_vertex (hi_mem true j₂)] at hd1
            cases (Prod.ext_iff.mp hd1).1
      have hsc_ne_core : ∀ p ∈ vnpIScaffEdges n, ∀ i j : Fin n, uEdgeVar (vnpINumV n) p.1 p.2 ≠
          uEdgeVar (vnpINumV n) (vnpIVertex n hn false i.1 1) (vnpIVertex n hn true j.1 1) := fun p hp i j heq => by
        rw [uEdgeVar_eq_iff] at heq
        simp only [vnpIScaffEdges, List.mem_map, vnpIScaffPairs, List.mem_flatMap, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_finRange, true_and] at hp
        obtain ⟨q, ⟨r, _, k, hq⟩, rfl⟩ := hp
        have hp_same : (vnpIDecode n (vnpIEnum n q.1)).1 = (vnpIDecode n (vnpIEnum n q.2)).1 := by
          have h1 : q.1.1.1 = r ∧ q.2.1.1 = r := by
            dsimp only [vnpICycEdges] at hq; rcases List.mem_cons.mp hq with rfl | hc
            · exact ⟨rfl, rfl⟩
            · simp only [List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; exact ⟨rfl, rfl⟩
          simp [vnpIDecode, h1.1, h1.2]
        have hc_diff : (vnpIDecode n (vnpIVertex n hn false i.1 1)).1 ≠
            (vnpIDecode n (vnpIVertex n hn true j.1 1)).1 := by
          rw [vnpIDecode_vertex ((mem_vnpIVertList_iff n false i.1 1).mpr ⟨hn, i.isLt, by simp [vnpILen]⟩),
            vnpIDecode_vertex ((mem_vnpIVertList_iff n true j.1 1).mpr ⟨hn, j.isLt, by simp [vnpILen]⟩)]
          exact Bool.false_ne_true
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hc_diff (by
          dsimp only at h1 h2; first | rwa [h1, h2] at hp_same | (rw [h1, h2] at hp_same; exact hp_same.symm))
      have hsc_one : vnpIScaffProd S n (fun j => (σ n j).eval ι x) = 1 := by
        unfold vnpIScaffProd; refine List.prod_eq_one fun s hs => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
        have hnot : ¬ ∃ (i j : Fin n), uEdgeVar (vnpINumV n) p.1 p.2 =
            uEdgeVar (vnpINumV n) (vnpIVertex n hn false i.1 1) (vnpIVertex n hn true j.1 1) :=
          fun ⟨i, j, heq⟩ => hsc_ne_core p hp i j heq
        dsimp only [σ]; simp only [hn, ↓reduceDIte]
        split_ifs with h2 h3
        · exact absurd h2 hnot
        · simp [PProjAtom.eval]
        · exact absurd ⟨p, hp, rfl⟩ h3
      rw [hsc_one, one_mul]; congr 1; funext k; dsimp only [σ]
      let i : Fin n := ⟨k.1 / n, Nat.div_lt_of_lt_mul k.isLt⟩; let j : Fin n := ⟨k.1 % n, Nat.mod_lt _ hn⟩
      have hex : ∃ (i' j' : Fin n), uEdgeVar (vnpINumV n) (vnpIVertex n hn false i.1 1)
          (vnpIVertex n hn true j.1 1) = uEdgeVar (vnpINumV n) (vnpIVertex n hn false i'.1 1)
          (vnpIVertex n hn true j'.1 1) := ⟨i, j, rfl⟩
      simp only [hn, ↓reduceDIte]; split_ifs with hex'
      · have hpair := @hu_core_inj i j hex'.choose hex'.choose_spec.choose hex'.choose_spec.choose_spec
        simp only [PProjAtom.eval]; congr 1; refine Fin.ext ?_; dsimp only [matEntryIdx]
        rw [congrArg Fin.val hpair.2.symm, congrArg Fin.val hpair.1.symm, Nat.mul_comm (↑k / n) n]
        exact Nat.div_add_mod k.1 n
      · exact absurd hex hex'
      · exact absurd hex hex'
    · have hn0 : n = 0 := by omega
      subst hn0; simp [vnpIScaffProd, vnpIScaffEdges, vnpIScaffPairs, permanentFamily, allPermFns]
/-- **Theorem 25 (`CLV18`, `VNP`-Membership & `Perm`-Equivalence of Undirected `IH`):**
Over every commutative ring `[CommRing R]`, `clv18VNPIHFamily R` satisfies
`f_{G_n, H_n, IH} = α_n · Perm_n`, lies in `InVNP R`, is `p`-projection bi-equivalent to
`permanentFamily R` (`≡_p`), and is `IsVNPComplete R` under any `IsVNPHard R (permanentFamily R)`
premise. -/
theorem clv18_theorem25_vnp_ih (R : Type) [CommRing R] :
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (y : Fin ((clv18VNPIHFamily R).numVars n) → S),
      (clv18VNPIHFamily R).evalHom ι n y = vnpIScaffProd S n y * (permanentFamily R).evalHom ι n (fun k =>
        if hn : 0 < n then y (uEdgeVar (vnpINumV n) (vnpIVertex n hn false (k.1 / n) 1)
          (vnpIVertex n hn true (k.1 % n) 1)) else 0)) ∧
    InVNP R (clv18VNPIHFamily R) ∧ IsPPolyEquiv R (clv18VNPIHFamily R) (permanentFamily R) ∧
    (IsVNPHard R (permanentFamily R) → IsVNPComplete R (clv18VNPIHFamily R)) := by
  have heq := clv18_vnp_ih_equiv_perm R
  have hv : IsPolyBounded (clv18VNPIHFamily R).numVars := ⟨64, 4, fun n => by
    change vnpINumV n * vnpINumV n ≤ 64 * (n + 2) ^ 4
    have h1 : vnpINumV n ≤ 8 * (n + 2) ^ 2 := (vnpI_vert_len_le n).trans (by nlinarith)
    exact (Nat.mul_le_mul h1 h1).trans (le_of_eq (by ring))⟩
  have hin : InVNP R (clv18VNPIHFamily R) := inVNP_of_isPProjection hv heq.1 (permanent_in_vnp R)
  exact ⟨fun {_S} _ ι n y => vnpI_eval_eq_scaff_mul_perm ι n y, hin, heq,
    fun hperm => ⟨hin, fun P hP => (hperm P hP).trans heq.2⟩⟩
/-! ## Section 3: Theorem 26 (`VNP`-Completeness of Directed `DH = IDH`, `[CLV18-E6]`) -/
private abbrev vnpDNumV (n : Nat) : Nat := if n = 0 then 0 else 2 + 2 * n
private def vnpDX (n : Nat) (hn : 0 < n) : Fin (vnpDNumV n) := ⟨0, by dsimp [vnpDNumV]; split_ifs <;> omega⟩
private def vnpDY (n : Nat) (hn : 0 < n) : Fin (vnpDNumV n) := ⟨1, by dsimp [vnpDNumV]; split_ifs <;> omega⟩
private def vnpDU (n : Nat) (i : Fin n) : Fin (vnpDNumV n) :=
  ⟨2 + i.1, by have := i.isLt; dsimp [vnpDNumV]; split_ifs <;> omega⟩
private def vnpDV (n : Nat) (i : Fin n) : Fin (vnpDNumV n) :=
  ⟨2 + n + i.1, by have := i.isLt; dsimp [vnpDNumV]; split_ifs <;> omega⟩
private def vnpDLtPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun j => (List.finRange j.1).map fun i => (⟨i.1, Nat.lt_trans i.isLt j.isLt⟩, j)
private def vnpDNePairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j => decide (j ≠ i)).map fun j => (i, j)
private theorem list_sum_map_succ (xs : List Nat) : (xs.map (· + 1)).sum = xs.sum + xs.length := by
  induction xs with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
private theorem finRange_sum_double : ∀ k : Nat, 2 * ((List.finRange k).map Fin.val).sum = k * (k - 1)
  | 0 => rfl
  | k + 1 => by
      have ih := finRange_sum_double k
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.val_zero, Nat.zero_add, List.map_map,
        (by rw [List.map_map]; rfl :
          (List.finRange k).map (Fin.val ∘ Fin.succ) = ((List.finRange k).map Fin.val).map (· + 1)),
        list_sum_map_succ, List.length_map, List.length_finRange, Nat.mul_add, ih]
      cases k with | zero => simp | succ m =>
        have : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        simp only [Nat.add_sub_cancel]; omega
private theorem vnpDLtPairs_length (n : Nat) : (vnpDLtPairs n).length = n * (n - 1) / 2 := by
  unfold vnpDLtPairs; rw [List.length_flatMap, show ((List.finRange n).map fun j : Fin n =>
      ((List.finRange j.1).map fun i => ((⟨i.1, Nat.lt_trans i.isLt j.isLt⟩ : Fin n), j)).length) =
      (List.finRange n).map Fin.val from List.map_congr_left fun j _ => by simp]
  have hd := finRange_sum_double n; omega
private theorem vnpDNePairs_length (n : Nat) : (vnpDNePairs n).length = 2 * (n * (n - 1) / 2) := by
  unfold vnpDNePairs; rw [List.length_flatMap]
  have hfilt : ∀ i : Fin n, ((List.finRange n).filter fun j => decide (j ≠ i)).length = n - 1 := fun i => by
    have hperm : (i :: (List.finRange n).filter fun j => decide (j ≠ i)).Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange n).filter _⟩)
        (List.nodup_finRange n)).mpr fun x => by
          simp only [List.mem_cons, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact ⟨fun _ => trivial, fun _ => by by_cases hx : x = i <;> [exact Or.inl hx; exact Or.inr hx]⟩
    have hlen := hperm.length_eq; simp only [List.length_cons, List.length_finRange] at hlen; omega
  rw [show ((List.finRange n).map fun i : Fin n => (((List.finRange n).filter fun j => decide (j ≠ i)).map
      fun j => (i, j)).length).sum = n * (n - 1) from by
    rw [show ((List.finRange n).map fun i : Fin n => (((List.finRange n).filter fun j => decide (j ≠ i)).map
        fun j => (i, j)).length) = (List.finRange n).map fun _ => n - 1 from
      List.map_congr_left fun i _ => by rw [List.length_map, hfilt i], list_map_const_sum, List.length_finRange]]
  have hd := finRange_sum_double n; omega
private theorem mem_vnpDNePairs_iff {n : Nat} (p : Fin n × Fin n) : p ∈ vnpDNePairs n ↔ p.1 ≠ p.2 := by
  simp only [vnpDNePairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.ext_iff]
  exact ⟨fun ⟨_, _, hne, rfl, rfl⟩ => hne.symm, fun h => ⟨p.1, p.2, h.symm, rfl, rfl⟩⟩
private theorem vnpDNePairs_nodup (n : Nat) : (vnpDNePairs n).Nodup := by
  unfold vnpDNePairs; rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange n).filter _).map fun a b h => (Prod.ext_iff.mp h).2,
    (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => List.disjoint_left.mpr fun p h1 h2 => ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (Prod.ext_iff.mp h2).1.symm
private theorem list_prod_bij_mem {S α : Type} [CommRing S] [DecidableEq α] (xs : List α) (hnodup : xs.Nodup)
    (f : α → α) (hf_bij : Function.Bijective f) (hf_mem : ∀ x, f x ∈ xs ↔ x ∈ xs) (g : α → S) :
    (xs.map (g ∘ f)).prod = (xs.map g).prod := by
  have hp : (xs.map f).Perm xs := (List.perm_ext_iff_of_nodup (hnodup.map hf_bij.1) hnodup).mpr fun y => by
    simp only [List.mem_map]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ (hf_mem x).mpr hx,
      fun hy => let ⟨x, hx⟩ := hf_bij.2 y; ⟨x, (hf_mem x).mp (hx.symm ▸ hy), hx⟩⟩
  rw [← List.map_map]; exact list_prod_perm_eq hp g
private def vnpDCoreEdges (n : Nat) : List (Fin (vnpDNumV n) × Fin (vnpDNumV n)) :=
  if _ : 0 < n then (List.finRange n).map fun i => (vnpDU n i, vnpDV n i) else []
private def vnpDScaffEdges (n : Nat) : List (Fin (vnpDNumV n) × Fin (vnpDNumV n)) :=
  if hn : 0 < n then [(vnpDX n hn, vnpDY n hn)] ++ ((List.finRange n).map fun i => (vnpDX n hn, vnpDU n i)) ++
    ((List.finRange n).map fun i => (vnpDU n i, vnpDY n hn)) ++
    ((List.finRange n).map fun i => (vnpDY n hn, vnpDV n i)) ++
    ((vnpDNePairs n).map fun p => (vnpDU n p.1, vnpDU n p.2)) ++
    ((vnpDLtPairs n).map fun p => (vnpDV n p.1, vnpDV n p.2)) else []
private abbrev vnpDG (n : Nat) : DGraph := ⟨vnpDNumV n, vnpDCoreEdges n ++ vnpDScaffEdges n⟩
private theorem vnpDG_edges_len (n : Nat) :
    (vnpDG n).edges.length = if n = 0 then 0 else 4 * n + 1 + 3 * (n * (n - 1) / 2) := by
  by_cases hn : 0 < n
  · simp only [vnpDG, vnpDCoreEdges, vnpDScaffEdges, hn, Nat.ne_of_gt hn, ↓reduceDIte, ↓reduceIte,
      List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange,
      vnpDNePairs_length, vnpDLtPairs_length]; ring
  · have hn0 : n = 0 := by omega
    subst hn0; simp [vnpDG, vnpDCoreEdges, vnpDScaffEdges]
private def vnpDAdjB (n : Nat) (a b : Fin (vnpDNumV n)) : Bool :=
  (decide (a.1 = 0) && decide (b.1 = 1)) || (decide (a.1 = 0) && decide (2 ≤ b.1) && decide (b.1 < 2 + n)) ||
  (decide (2 ≤ a.1) && decide (a.1 < 2 + n) && decide (b.1 = 1)) || (decide (a.1 = 1) && decide (2 + n ≤ b.1)) ||
  (decide (2 ≤ a.1) && decide (a.1 < 2 + n) && decide (2 ≤ b.1) && decide (b.1 < 2 + n) && decide (a.1 ≠ b.1)) ||
  (decide (2 ≤ a.1) && decide (a.1 < 2 + n) && decide (2 + n ≤ b.1)) ||
  (decide (2 + n ≤ a.1) && decide (2 + n ≤ b.1) && decide (a.1 < b.1))
private abbrev vnpDH (n : Nat) : DGraph :=
  mkDGraphFromAdj (Equiv.refl (Fin (vnpDNumV n))) (List.finRange (vnpDNumV n)) (vnpDAdjB n)
private theorem vnpDH_adj_iff (n : Nat) (a b : Fin (vnpDNumV n)) : (vnpDH n).adj a b = true ↔ vnpDAdjB n a b = true :=
  mkDGraphFromAdj_adj_iff (Equiv.refl _) (List.finRange _) List.mem_finRange (vnpDAdjB n) a b
private def vnpDRank (n : Nat) (v : Fin (vnpDNumV n)) : Nat :=
  if v.1 = 0 then 0 else if v.1 = 1 then 2 else if v.1 < 2 + n then 1 else 3 + (v.1 - (2 + n))
private theorem vnpDAdjB_irrefl (n : Nat) (a : Fin (vnpDNumV n)) : vnpDAdjB n a a = false := by
  by_contra h; have h1 := Bool.eq_true_of_not_eq_false h
  simp only [vnpDAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (((((⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) |
    ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩ <;> omega
private theorem vnpDAdjB_rank_le {n : Nat} {a b : Fin (vnpDNumV n)} (h : vnpDAdjB n a b = true) :
    vnpDRank n a ≤ vnpDRank n b := by
  simp only [vnpDAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; dsimp only [vnpDRank]
  rcases h with (((((⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) |
    ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩ <;> split_ifs <;> omega
private theorem vnpDAdjB_rank_lt_of_ge2 {n : Nat} {a b : Fin (vnpDNumV n)} (h : vnpDAdjB n a b = true)
    (ha : 2 ≤ vnpDRank n a) : vnpDRank n a < vnpDRank n b := by
  simp only [vnpDAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; dsimp only [vnpDRank] at ha ⊢
  rcases h with (((((⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) |
    ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩ <;> split_ifs at ha ⊢ <;> omega
private theorem vnpDAdjB_rank_lt_one {a b : Fin (vnpDNumV 1)} (h : vnpDAdjB 1 a b = true) :
    vnpDRank 1 a < vnpDRank 1 b := by
  simp only [vnpDAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; dsimp only [vnpDRank]
  rcases h with (((((⟨_, _⟩ | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) |
    ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩ <;> split_ifs <;> omega
private theorem vnpDAdjB_rank_eq_one {n : Nat} {a b : Fin (vnpDNumV n)} (hab : vnpDAdjB n a b = true)
    (hba : vnpDAdjB n b a = true) : vnpDRank n a = 1 := by
  by_contra hne; have h1 := vnpDAdjB_rank_le hab; have h2 := vnpDAdjB_rank_le hba
  have heq : vnpDRank n a = vnpDRank n b := by omega
  by_cases ha2 : 2 ≤ vnpDRank n a
  · exact Nat.lt_irrefl _ (heq ▸ vnpDAdjB_rank_lt_of_ge2 hab ha2)
  · have ha0 : vnpDRank n a = 0 := by omega
    have hb0 : vnpDRank n b = 0 := by omega
    have haz : a.1 = 0 := by by_contra hnz; dsimp only [vnpDRank] at ha0; split_ifs at ha0; all_goals omega
    have hbz : b.1 = 0 := by by_contra hnz; dsimp only [vnpDRank] at hb0; split_ifs at hb0; all_goals omega
    have hab_eq : a = b := Fin.ext (haz.trans hbz.symm); subst hab_eq; rw [vnpDAdjB_irrefl] at hab; cases hab
private theorem vnpDRank_le {n : Nat} (hn : 0 < n) (a : Fin (vnpDNumV n)) : vnpDRank n a ≤ 2 + n := by
  have ha : a.1 < 2 + 2 * n := by simpa [vnpDNumV, Nat.ne_of_gt hn] using a.isLt
  dsimp only [vnpDRank]; split_ifs <;> omega
private theorem vnpDRank_eq_zero {n : Nat} (hn : 0 < n) {a : Fin (vnpDNumV n)} (h : vnpDRank n a = 0) :
    a = vnpDX n hn :=
  if h0 : a.1 = 0 then Fin.ext h0 else by exfalso; dsimp only [vnpDRank] at h; split_ifs at h; all_goals omega
private theorem vnpDRank_eq_two {n : Nat} (hn : 0 < n) {a : Fin (vnpDNumV n)} (h : vnpDRank n a = 2) :
    a = vnpDY n hn :=
  if h1 : a.1 = 1 then Fin.ext h1 else by exfalso; dsimp only [vnpDRank] at h; split_ifs at h; all_goals omega
private theorem vnpDRank_eq_one {n : Nat} {a : Fin (vnpDNumV n)} (h : vnpDRank n a = 1) : ∃ i : Fin n, a = vnpDU n i :=
  if h2 : 2 ≤ a.1 ∧ a.1 < 2 + n then ⟨⟨a.1 - 2, by omega⟩, Fin.ext (by dsimp [vnpDU]; omega)⟩
  else by exfalso; dsimp only [vnpDRank] at h; split_ifs at h; all_goals omega
private theorem vnpDRank_eq_add3 {n k : Nat} (hn : 0 < n) {a : Fin (vnpDNumV n)} (h : vnpDRank n a = 3 + k) :
    ∃ hk : k < n, a = vnpDV n ⟨k, hk⟩ := by
  have ha : a.1 < 2 + 2 * n := by simpa [vnpDNumV, Nat.ne_of_gt hn] using a.isLt
  dsimp only [vnpDRank] at h; split_ifs at h <;> try omega
  exact ⟨by omega, Fin.ext (by dsimp [vnpDV]; omega)⟩
private def vnpDMap (n : Nat) (σ : Fin n → Fin n) (v : Fin (vnpDNumV n)) : Fin (vnpDNumV n) :=
  if h : 2 ≤ v.1 ∧ v.1 < 2 + n then vnpDU n (σ ⟨v.1 - 2, by omega⟩) else v
private theorem vnpDG_mem_adjB {n : Nat} {a b : Fin (vnpDNumV n)} (hm : (a, b) ∈ (vnpDG n).edges) :
    vnpDAdjB n a b = true := by
  by_cases hn : 0 < n
  · dsimp only [vnpDG, vnpDCoreEdges, vnpDScaffEdges] at hm
    simp only [hn, ↓reduceDIte, List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false, Prod.ext_iff] at hm
    rcases hm with ⟨i, rfl, rfl⟩ | (((((⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩) | ⟨i, rfl, rfl⟩) | ⟨i, rfl, rfl⟩) |
      ⟨p, hp, rfl, rfl⟩) | ⟨p, hp, rfl, rfl⟩)
    · simp [vnpDAdjB, vnpDU, vnpDV]
    · simp [vnpDAdjB, vnpDX, vnpDY]
    · simp [vnpDAdjB, vnpDX, vnpDU]
    · simp [vnpDAdjB, vnpDU, vnpDY]
    · simp [vnpDAdjB, vnpDY, vnpDV]
    · rw [mem_vnpDNePairs_iff] at hp; have : p.1.1 ≠ p.2.1 := fun h => hp (Fin.ext h); simp [vnpDAdjB, vnpDU]; omega
    · simp only [vnpDLtPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hp
      obtain ⟨j, i, _, rfl⟩ := hp; simp [vnpDAdjB, vnpDV]
  · have hn0 : n = 0 := by omega
    subst hn0; simp [vnpDG, vnpDCoreEdges, vnpDScaffEdges] at hm
private theorem vnpDMap_hom_and_inj (n : Nat) {σ : Fin n → Fin n} (hbij : Function.Bijective σ) :
    isDGraphHomB (vnpDG n) (vnpDH n) (vnpDMap n σ) = true ∧ Function.Injective (vnpDMap n σ) := by
  constructor
  · dsimp only [isDGraphHomB]; rw [List.all_eq_true]; intro ⟨a, b⟩ hab
    change (vnpDH n).adj (vnpDMap n σ a) (vnpDMap n σ b) = true; rw [vnpDH_adj_iff]
    have ha := vnpDG_mem_adjB hab; simp only [vnpDAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
    have hfix : ∀ v : Fin (vnpDNumV n), ¬ (2 ≤ v.1 ∧ v.1 < 2 + n) → vnpDMap n σ v = v :=
      fun v hv => by simp only [vnpDMap, hv, ↓reduceDIte]
    have hu : ∀ v : Fin (vnpDNumV n), (h : 2 ≤ v.1 ∧ v.1 < 2 + n) →
        2 ≤ (vnpDMap n σ v).1 ∧ (vnpDMap n σ v).1 < 2 + n := fun v hv => by
      simp only [vnpDMap, hv]; dsimp [vnpDU]; omega
    rcases ha with (((((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩) |
      ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
    · left; left; left; left; left; left; rw [hfix a (by omega), hfix b (by omega)]; exact ⟨h1, h2⟩
    · left; left; left; left; left; right; rw [hfix a (by omega)]; exact ⟨⟨h1, (hu b ⟨h2, h3⟩).1⟩, (hu b ⟨h2, h3⟩).2⟩
    · left; left; left; left; right; rw [hfix b (by omega)]; exact ⟨⟨(hu a ⟨h1, h2⟩).1, (hu a ⟨h1, h2⟩).2⟩, h3⟩
    · left; left; left; right; rw [hfix a (by omega), hfix b (by omega)]; exact ⟨h1, h2⟩
    · left; left; right; have ha1 := hu a ⟨h1, h2⟩; have hb1 := hu b ⟨h3, h4⟩
      refine ⟨⟨⟨⟨ha1.1, ha1.2⟩, hb1.1⟩, hb1.2⟩, fun heq => h5 ?_⟩
      simp only [vnpDMap, h1, h2, h3, h4, and_self, ↓reduceDIte] at heq; dsimp [vnpDU] at heq
      have hfin := congrArg Fin.val (hbij.1 (Fin.ext (Nat.add_left_cancel heq))); dsimp only at hfin; omega
    · left; right; rw [hfix b (by omega)]; exact ⟨⟨(hu a ⟨h1, h2⟩).1, (hu a ⟨h1, h2⟩).2⟩, h3⟩
    · right; rw [hfix a (by omega), hfix b (by omega)]; exact ⟨⟨h1, h2⟩, h3⟩
  · intro a b hab; dsimp only [vnpDMap] at hab; split_ifs at hab with ha hb hb
    · have hval := congrArg Fin.val hab; dsimp [vnpDU] at hval
      let a' : Fin n := ⟨a.1 - 2, by omega⟩; let b' : Fin n := ⟨b.1 - 2, by omega⟩
      have hσ : (σ a').1 = (σ b').1 := by dsimp [a', b']; omega
      have hfin := congrArg Fin.val (hbij.1 (Fin.ext hσ)); dsimp [a', b'] at hfin; exact Fin.ext (by omega)
    · have hval := congrArg Fin.val hab; dsimp [vnpDU] at hval; omega
    · have hval := congrArg Fin.val hab; dsimp [vnpDU] at hval; omega
    · exact hab
private theorem vnpD_rigidity (n : Nat) (hn : 0 < n) {φ : Fin (vnpDG n).numV → Fin (vnpDH n).numV}
    (hhom : isDGraphHomB (vnpDG n) (vnpDH n) φ = true) :
    ∃ σ : Fin n → Fin n, Function.Bijective σ ∧ φ = vnpDMap n σ := by
  rw [isDGraphHomB, List.all_eq_true] at hhom
  have hadj : ∀ a b : Fin (vnpDNumV n), (a, b) ∈ (vnpDG n).edges → vnpDAdjB n (φ a) (φ b) = true :=
    fun a b hm => (vnpDH_adj_iff n _ _).mp (hhom (a, b) hm)
  have hmem_xu : ∀ i : Fin n, (vnpDX n hn, vnpDU n i) ∈ (vnpDG n).edges := fun i => by simp [vnpDG, vnpDScaffEdges, hn]
  have hmem_uy : ∀ i : Fin n, (vnpDU n i, vnpDY n hn) ∈ (vnpDG n).edges := fun i => by simp [vnpDG, vnpDScaffEdges, hn]
  have hmem_yv : ∀ i : Fin n, (vnpDY n hn, vnpDV n i) ∈ (vnpDG n).edges := fun i => by simp [vnpDG, vnpDScaffEdges, hn]
  have hmem_uu : ∀ i j : Fin n, i ≠ j → (vnpDU n i, vnpDU n j) ∈ (vnpDG n).edges := fun i j hne =>
    List.mem_append_right _ (by
      dsimp only [vnpDScaffEdges]; simp only [hn, ↓reduceDIte]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(i, j), (mem_vnpDNePairs_iff (i, j)).mpr hne, rfl⟩)))
  have hmem_vv : ∀ i j : Fin n, i.1 < j.1 → (vnpDV n i, vnpDV n j) ∈ (vnpDG n).edges := fun i j hlt =>
    List.mem_append_right _ (by
      dsimp only [vnpDScaffEdges]; simp only [hn, ↓reduceDIte]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), by
        simp only [vnpDLtPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
        exact ⟨j, ⟨i.1, hlt⟩, Prod.ext (Fin.ext rfl) rfl⟩, rfl⟩))
  by_cases hn1 : n = 1
  · subst hn1; let i0 : Fin 1 := ⟨0, Nat.one_pos⟩
    have h01 := vnpDAdjB_rank_lt_one (hadj _ _ (hmem_xu i0))
    have h12 := vnpDAdjB_rank_lt_one (hadj _ _ (hmem_uy i0))
    have h23 := vnpDAdjB_rank_lt_one (hadj _ _ (hmem_yv i0)); have hle := vnpDRank_le hn (φ (vnpDV 1 i0))
    have hx := vnpDRank_eq_zero hn (by omega : vnpDRank 1 (φ (vnpDX 1 hn)) = 0)
    have hy := vnpDRank_eq_two hn (by omega : vnpDRank 1 (φ (vnpDY 1 hn)) = 2)
    obtain ⟨u, hu⟩ := vnpDRank_eq_one (n := 1) (by omega : vnpDRank 1 (φ (vnpDU 1 i0)) = 1)
    have hu0 := hu.trans (congrArg (vnpDU 1) (Subsingleton.elim u i0))
    obtain ⟨_, hv⟩ := vnpDRank_eq_add3 hn (by omega : vnpDRank 1 (φ (vnpDV 1 i0)) = 3 + 0)
    refine ⟨id, Function.bijective_id, funext fun v => ?_⟩; have hvlt : v.1 < 4 := v.isLt
    have hmap_id : ∀ w : Fin (vnpDNumV 1), w = vnpDMap 1 id w := fun w => by
      dsimp only [vnpDMap]; split_ifs with h <;> [exact Fin.ext (by dsimp [vnpDU]; omega); rfl]
    rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 ∨ v.1 = 3) with h0 | h0 | h0 | h0
    · rw [show v = vnpDX 1 hn from Fin.ext h0, hx]; exact hmap_id _
    · rw [show v = vnpDY 1 hn from Fin.ext h0, hy]; exact hmap_id _
    · rw [show v = vnpDU 1 i0 from Fin.ext h0, hu0]; exact hmap_id _
    · rw [show v = vnpDV 1 i0 from Fin.ext h0, hv]; exact hmap_id _
  · have hn2 : 2 ≤ n := by omega
    have hu_in : ∀ i : Fin n, ∃ u : Fin n, φ (vnpDU n i) = vnpDU n u := fun i => by
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
      have hne : i ≠ j := fun h => by
        have hv := congrArg Fin.val h; dsimp [j] at hv
        by_cases hlt : i.1 + 1 < n <;> [rw [Nat.mod_eq_of_lt hlt] at hv;
          rw [show i.1 + 1 = n by omega, Nat.mod_self] at hv] <;> omega
      exact vnpDRank_eq_one (vnpDAdjB_rank_eq_one (hadj _ _ (hmem_uu i j hne)) (hadj _ _ (hmem_uu j i hne.symm)))
    choose σ hσ using hu_in
    have hσ_inj : Function.Injective σ := fun i₁ i₂ heq => by
      by_contra hne; have h1 := hadj _ _ (hmem_uu i₁ i₂ hne); rw [hσ i₁, hσ i₂, heq, vnpDAdjB_irrefl] at h1; cases h1
    have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
    have hx_eq : φ (vnpDX n hn) = vnpDX n hn := by
      have hle := vnpDAdjB_rank_le (hadj _ _ (hmem_xu ⟨0, hn⟩)); rw [hσ ⟨0, hn⟩] at hle
      have hr1 : vnpDRank n (vnpDU n (σ ⟨0, hn⟩)) = 1 := by dsimp [vnpDRank, vnpDU]; split_ifs <;> omega
      have hne1 : vnpDRank n (φ (vnpDX n hn)) ≠ 1 := fun h1 => by
        obtain ⟨k, hk⟩ := vnpDRank_eq_one h1; obtain ⟨i, hi⟩ := hσ_bij.2 k
        have hbad := hadj _ _ (hmem_xu i); rw [hk, hσ i, hi, vnpDAdjB_irrefl] at hbad; cases hbad
      exact vnpDRank_eq_zero hn (by omega)
    have hy_ge2 : 2 ≤ vnpDRank n (φ (vnpDY n hn)) := by
      have hle := vnpDAdjB_rank_le (hadj _ _ (hmem_uy ⟨0, hn⟩)); rw [hσ ⟨0, hn⟩] at hle
      have hr1 : vnpDRank n (vnpDU n (σ ⟨0, hn⟩)) = 1 := by dsimp [vnpDRank, vnpDU]; split_ifs <;> omega
      have hne1 : vnpDRank n (φ (vnpDY n hn)) ≠ 1 := fun h1 => by
        obtain ⟨k, hk⟩ := vnpDRank_eq_one h1; obtain ⟨i, hi⟩ := hσ_bij.2 k
        have hbad := hadj _ _ (hmem_uy i); rw [hk, hσ i, hi, vnpDAdjB_irrefl] at hbad; cases hbad
      omega
    have hv_lb : ∀ k (hk : k < n), 3 + k ≤ vnpDRank n (φ (vnpDV n ⟨k, hk⟩)) := fun k => by
      induction k with
      | zero => intro hk; have h0 := vnpDAdjB_rank_lt_of_ge2 (hadj _ _ (hmem_yv ⟨0, hk⟩)) hy_ge2; omega
      | succ k ih =>
          intro hk; have hih := ih (by omega)
          have hst := vnpDAdjB_rank_lt_of_ge2 (hadj _ _ (hmem_vv ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp))) (by omega)
          omega
    have hv_ub : ∀ d k (hk : k < n), d = n - 1 - k → vnpDRank n (φ (vnpDV n ⟨k, hk⟩)) ≤ 2 + n - d := fun d => by
      induction d with
      | zero => intro _ _ _; exact vnpDRank_le hn _
      | succ d ih =>
          intro k hk _
          have hkn : k + 1 < n := by omega
          have hlb := hv_lb k hk; have hih := ih (k + 1) hkn (by omega)
          have hst := vnpDAdjB_rank_lt_of_ge2 (hadj _ _ (hmem_vv ⟨k, hk⟩ ⟨k + 1, hkn⟩ (by simp))) (by omega); omega
    have hv_eq : ∀ i : Fin n, φ (vnpDV n i) = vnpDV n i := fun i => by
      have hlo := hv_lb i.1 i.isLt; have hhi := hv_ub (n - 1 - i.1) i.1 i.isLt rfl; rw [Fin.eta] at hlo hhi
      exact (vnpDRank_eq_add3 hn (by omega : vnpDRank n (φ (vnpDV n i)) = 3 + i.1)).2
    have hy_eq : φ (vnpDY n hn) = vnpDY n hn := by
      have hlt := vnpDAdjB_rank_lt_of_ge2 (hadj _ _ (hmem_yv ⟨0, hn⟩)) hy_ge2; rw [hv_eq ⟨0, hn⟩] at hlt
      have hr0 : vnpDRank n (vnpDV n ⟨0, hn⟩) = 3 := by dsimp [vnpDRank, vnpDV]; split_ifs <;> omega
      exact vnpDRank_eq_two hn (by omega)
    refine ⟨σ, hσ_bij, funext fun v => ?_⟩
    have hvlt : v.1 < 2 + 2 * n := by simpa [vnpDNumV, Nat.ne_of_gt hn] using v.isLt
    dsimp only [vnpDMap]; split_ifs
    · rw [show φ v = φ (vnpDU n ⟨v.1 - 2, by omega⟩) from congrArg φ (Fin.ext (by dsimp [vnpDU]; omega)), hσ _]
    · rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ 2 + n ≤ v.1) with hv0 | hv1 | _
      · rw [show v = vnpDX n hn from Fin.ext hv0, hx_eq]
      · rw [show v = vnpDY n hn from Fin.ext hv1, hy_eq]
      · rw [show φ v = φ (vnpDV n ⟨v.1 - (2 + n), by omega⟩) from
          congrArg φ (Fin.ext (by dsimp [vnpDV]; omega)), hv_eq _]
        exact Fin.ext (by dsimp [vnpDV]; omega)
/-- Directed scaffold polynomial `α_n(Y)` for Theorem 26 (`CLV18`), equal to the product of all
non-matching edge weights in `vnpDG n`. -/
def vnpDScaffProd (S : Type) [CommRing S] (n : Nat) (y : Fin (vnpDNumV n * vnpDNumV n) → S) : S :=
  ((vnpDScaffEdges n).map fun e => y (dEdgeVar (vnpDNumV n) e.1 e.2)).prod
private theorem vnpD_hom_monomial_factor {S : Type} [CommRing S] (n : Nat) (hn : 0 < n)
    {σ : Fin n → Fin n} (hbij : Function.Bijective σ) (y : Fin (vnpDNumV n * vnpDNumV n) → S) :
    dHomMonomial (vnpDG n) (vnpDMap n σ) y = vnpDScaffProd S n y *
      ((List.finRange n).map fun i => y (dEdgeVar (vnpDNumV n) (vnpDU n (σ i)) (vnpDV n i))).prod := by
  have hfix : ∀ v : Fin (vnpDNumV n), ¬ (2 ≤ v.1 ∧ v.1 < 2 + n) → vnpDMap n σ v = v :=
    fun v hv => by simp only [vnpDMap, hv, ↓reduceDIte]
  have hmap_u : ∀ i : Fin n, vnpDMap n σ (vnpDU n i) = vnpDU n (σ i) := fun i => by
    have hv : 2 ≤ (vnpDU n i).1 ∧ (vnpDU n i).1 < 2 + n := by dsimp [vnpDU]; omega
    simp only [vnpDMap, hv]; exact congrArg (vnpDU n) (congrArg σ (Fin.ext (by dsimp [vnpDU]; omega)))
  have hmap_x : vnpDMap n σ (vnpDX n hn) = vnpDX n hn := hfix _ (by dsimp [vnpDX]; omega)
  have hmap_y : vnpDMap n σ (vnpDY n hn) = vnpDY n hn := hfix _ (by dsimp [vnpDY]; omega)
  have hmap_v : ∀ i : Fin n, vnpDMap n σ (vnpDV n i) = vnpDV n i := fun i => hfix _ (by dsimp [vnpDV]; omega)
  have hp_bij : Function.Bijective (fun p : Fin n × Fin n => (σ p.1, σ p.2)) :=
    ⟨fun _ _ h => Prod.ext (hbij.1 (Prod.ext_iff.mp h).1) (hbij.1 (Prod.ext_iff.mp h).2),
     fun p => let ⟨a, ha⟩ := hbij.2 p.1; let ⟨b, hb⟩ := hbij.2 p.2; ⟨(a, b), Prod.ext ha hb⟩⟩
  unfold dHomMonomial vnpDScaffProd; dsimp only [vnpDG]; rw [List.map_append, List.prod_append, mul_comm]; congr 1
  · dsimp only [vnpDScaffEdges]
    simp only [hn, ↓reduceDIte, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.map_map, Function.comp_def, hmap_x, hmap_y, hmap_u, hmap_v]
    rw [show ((List.finRange n).map fun i => y (dEdgeVar (vnpDNumV n) (vnpDX n hn) (vnpDU n (σ i)))).prod =
          ((List.finRange n).map fun i => y (dEdgeVar (vnpDNumV n) (vnpDX n hn) (vnpDU n i))).prod from
        @list_prod_bij_mem S (Fin n) _ _ (List.finRange n) (List.nodup_finRange n) σ hbij (fun _ => by simp)
          (fun i => y (dEdgeVar (vnpDNumV n) (vnpDX n hn) (vnpDU n i))),
      show ((List.finRange n).map fun i => y (dEdgeVar (vnpDNumV n) (vnpDU n (σ i)) (vnpDY n hn))).prod =
          ((List.finRange n).map fun i => y (dEdgeVar (vnpDNumV n) (vnpDU n i) (vnpDY n hn))).prod from
        @list_prod_bij_mem S (Fin n) _ _ (List.finRange n) (List.nodup_finRange n) σ hbij (fun _ => by simp)
          (fun i => y (dEdgeVar (vnpDNumV n) (vnpDU n i) (vnpDY n hn))),
      show ((vnpDNePairs n).map fun p => y (dEdgeVar (vnpDNumV n) (vnpDU n (σ p.1)) (vnpDU n (σ p.2)))).prod =
          ((vnpDNePairs n).map fun p => y (dEdgeVar (vnpDNumV n) (vnpDU n p.1) (vnpDU n p.2))).prod from
        @list_prod_bij_mem S (Fin n × Fin n) _ _ (vnpDNePairs n) (vnpDNePairs_nodup n) _ hp_bij
          (fun p => by simp only [mem_vnpDNePairs_iff]; exact hbij.1.ne_iff)
          (fun p => y (dEdgeVar (vnpDNumV n) (vnpDU n p.1) (vnpDU n p.2)))]
  · dsimp only [vnpDCoreEdges]
    simp only [hn, ↓reduceDIte, List.map_map, Function.comp_def, hmap_u, hmap_v]
/-- **`CLV18` Theorem 26 Pattern Family (`DH`, Directed Homomorphism Polynomials):** -/
def clv18VNPDHFamily (R : Type) [CommRing R] : PolyFamily R := dirHomPolyFamily R vnpDG vnpDH
/-- **`CLV18` Theorem 26 Pattern Family (`IDH`, Injective Directed Homomorphism Polynomials):** -/
def clv18VNPIDHFamily (R : Type) [CommRing R] : PolyFamily R := injDirHomPolyFamily R vnpDG vnpDH
/-- **`CLV18` `[CLV18-E6]` `DH = IDH` Identity:**
Every directed homomorphism `vnpDG n → vnpDH n` is injective over every `[CommRing R]`. -/
theorem clv18_vnp_dh_eq_idh (R : Type) [CommRing R] : clv18VNPDHFamily R = clv18VNPIDHFamily R := by
  dsimp only [clv18VNPDHFamily, clv18VNPIDHFamily, dirHomPolyFamily, injDirHomPolyFamily]; congr 1
  funext S _ ι n y; refine dirHomPoly_eq_injDirHomPoly S (vnpDG n) (vnpDH n) (fun φ hφ => ?_) y
  by_cases hn : 0 < n
  · obtain ⟨σ, hbij, rfl⟩ := vnpD_rigidity n hn hφ; exact (vnpDMap_hom_and_inj n hbij).2
  · have hn0 : n = 0 := by omega
    subst hn0; exact fun a _ _ => Fin.elim0 a
private theorem vnpD_eval_eq_scaff_mul_perm {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) (n : Nat)
    (y : Fin (vnpDNumV n * vnpDNumV n) → S) : (clv18VNPDHFamily R).evalHom ι n y = vnpDScaffProd S n y *
      (permanentFamily R).evalHom ι n (fun k => if hn : 0 < n then
        y (dEdgeVar (vnpDNumV n) (vnpDU n ⟨k.1 % n, Nat.mod_lt _ hn⟩)
          (vnpDV n ⟨k.1 / n, Nat.div_lt_of_lt_mul k.isLt⟩)) else 0) := by
  dsimp only [clv18VNPDHFamily, dirHomPolyFamily]; by_cases hn : 0 < n
  · let φMap : (Fin n → Fin n) → Fin (vnpDG n).numV → Fin (vnpDH n).numV := fun σ v => vnpDMap n σ v
    have hext : Function.Injective φMap := fun σ₁ σ₂ heq => funext fun i => by
      have hmap : ∀ σ', vnpDMap n σ' (vnpDU n i) = vnpDU n (σ' i) := fun σ' => by
        have hv : 2 ≤ (vnpDU n i).1 ∧ (vnpDU n i).1 < 2 + n := by dsimp [vnpDU]; omega
        dsimp only [vnpDMap]; rw [dite_eq_left_of_eq_true (eq_true hv)]
        exact congrArg (vnpDU n) (congrArg σ' (Fin.ext (by dsimp [vnpDU]; omega)))
      have h1 := congrArg Fin.val (congrFun heq (vnpDU n i))
      dsimp only [φMap] at h1; rw [hmap σ₁, hmap σ₂] at h1; dsimp only [vnpDU] at h1; exact Fin.ext (by omega)
    have hperm : (dirHomList (vnpDG n) (vnpDH n)).Perm ((allPermFns n).map φMap) := by
      refine (List.perm_ext_iff_of_nodup (mem_dirHomList_iff _ _ fun _ => vnpDX n hn).2
        ((mem_allPermFns_iff_bijective (fun i => i)).2.map hext)).mpr fun φ => ?_
      rw [(mem_dirHomList_iff _ _ φ).1, List.mem_map]
      exact ⟨fun hhom => let ⟨σ, hbij, h⟩ := vnpD_rigidity n hn hhom
          ⟨σ, (mem_allPermFns_iff_bijective σ).1.mpr hbij, h.symm⟩,
        fun ⟨σ, hmem, h⟩ => h ▸ (vnpDMap_hom_and_inj n ((mem_allPermFns_iff_bijective σ).1.mp hmem)).1⟩
    dsimp only [dirHomPoly, permanentFamily]
    have hsum1 : ((dirHomList (vnpDG n) (vnpDH n)).map fun φ => dHomMonomial (vnpDG n) φ y).sum =
        ((allPermFns n).map fun σ => dHomMonomial (vnpDG n) (vnpDMap n σ) y).sum :=
      (list_sum_perm_eq hperm _).trans (congrArg List.sum (List.map_map ..))
    have hcongr : ((allPermFns n).map fun σ => dHomMonomial (vnpDG n) (vnpDMap n σ) y) =
        ((allPermFns n).map fun σ => vnpDScaffProd S n y * ((List.finRange n).map fun i => if hn : 0 < n then
          y (dEdgeVar (vnpDNumV n) (vnpDU n ⟨(matEntryIdx n i (σ i)).1 % n, Nat.mod_lt _ hn⟩)
            (vnpDV n ⟨(matEntryIdx n i (σ i)).1 / n,
              Nat.div_lt_of_lt_mul (matEntryIdx n i (σ i)).isLt⟩)) else 0).prod) :=
      List.map_congr_left fun σ hσ => by
        rw [vnpD_hom_monomial_factor n hn ((mem_allPermFns_iff_bijective σ).1.mp hσ) y]
        congr 1; congr 1; refine List.map_congr_left fun i _ => ?_
        obtain ⟨hdiv, hmod⟩ := matEntryIdx_div_mod i (σ i)
        simp only [hn, ↓reduceDIte]; congr 1; congr 1
        · exact congrArg (vnpDU n) (Fin.ext hmod.symm)
        · exact congrArg (vnpDV n) (Fin.ext hdiv.symm)
    exact hsum1.trans ((congrArg List.sum hcongr).trans (list_mul_sum _ _ _).symm)
  · have hn0 : n = 0 := by omega
    subst hn0; have hs0 : vnpDScaffEdges 0 = [] := by simp [vnpDScaffEdges]
    have hfun0 : (fun k : Fin ((permanentFamily R).numVars 0) => if hn : 0 < 0 then
        y (dEdgeVar (vnpDNumV 0) (vnpDU 0 ⟨k.1 % 0, Nat.mod_lt _ hn⟩)
          (vnpDV 0 ⟨k.1 / 0, Nat.div_lt_of_lt_mul k.isLt⟩)) else 0) =
        fun _ => 0 := funext fun k => Fin.elim0 k
    have hp0 : (permanentFamily R).evalHom ι 0 (fun _ => 0) = 1 := by
      simp [permanentFamily, allPermFns, allFinFns, isSurjBool]
    have hhom0 : dirHomList (vnpDG 0) (vnpDH 0) = [fun i => i.elim0] := by
      unfold dirHomList allFinFns isDGraphHomB
      have h1 : (vnpDG 0).edges = [] := by simp [vnpDG, vnpDCoreEdges, vnpDScaffEdges]
      change ((@List.filter (Fin (vnpDG 0).numV → Fin (vnpDH 0).numV) _ [fun i => i.elim0]) = _); rw [h1]; simp
    have hmain : dirHomPoly S (vnpDG 0) (vnpDH 0) y = 1 := by
      unfold dirHomPoly; rw [hhom0]; simp [dHomMonomial, vnpDG, vnpDCoreEdges, vnpDScaffEdges]
    have hsc0 : vnpDScaffProd S 0 y = 1 := by unfold vnpDScaffProd; rw [hs0]; simp
    exact hmain.trans (by rw [hsc0, hfun0, hp0, mul_one])
/-- **Mutual `p`-Projection Equivalence `clv18VNPDHFamily R ≡_p permanentFamily R` (Theorem 26):**
Over every commutative ring `[CommRing R]`, `clv18VNPDHFamily R` and `permanentFamily R` are
mutually `p`-reducible (`IsPPolyEquiv`). -/
theorem clv18_vnp_dh_equiv_perm (R : Type) [CommRing R] : IsPPolyEquiv R (clv18VNPDHFamily R) (permanentFamily R) := by
  constructor
  · let scaffAtoms (n : Nat) : List (PProjAtom R ((clv18VNPDHFamily R).numVars n)) :=
      (vnpDScaffEdges n).map fun e => .var (dEdgeVar (vnpDNumV n) e.1 e.2)
    let m (n : Nat) : Nat := (scaffAtoms n).length + n
    let σ (n : Nat) (idx : Fin ((permanentFamily R).numVars (m n))) : PProjAtom R ((clv18VNPDHFamily R).numVars n) :=
      let K := (scaffAtoms n).length; let r := idx.1 / (K + n); let c := idx.1 % (K + n)
      if hr : r < K then if r = c then (scaffAtoms n).getD r (.const 0) else .const 0
      else if c < K then .const 0 else if hn : 0 < n then
        if hr2 : r - K < n then if hc2 : c - K < n then
          .var (dEdgeVar (vnpDNumV n) (vnpDU n ⟨c - K, hc2⟩) (vnpDV n ⟨r - K, hr2⟩))
        else .const 0 else .const 0 else .const 0
    refine ⟨m, σ, ?_, fun {S} _ ι n y => ?_⟩
    · refine ⟨4, 2, fun n => ?_⟩
      have hlen_scaff : (scaffAtoms n).length ≤ 1 + 3 * n + 2 * (n * n) := by
        dsimp only [scaffAtoms, vnpDScaffEdges]; split_ifs with hn
        · simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
            List.length_finRange, vnpDNePairs_length, vnpDLtPairs_length]
          have hnd : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1); omega
        · simp
      have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      dsimp only [m]; nlinarith
    · let K := (scaffAtoms n).length; let ds : Fin K → S := fun k => ((scaffAtoms n).getD k.1 (.const 0)).eval ι y
      let B : Fin n → Fin n → S := fun i j => if _ : 0 < n then y (dEdgeVar (vnpDNumV n) (vnpDU n j) (vnpDV n i)) else 0
      have hds_prod : ((List.finRange K).map ds).prod = vnpDScaffProd S n y := by
        rw [show ((List.finRange K).map ds) = (scaffAtoms n).map (PProjAtom.eval ι y) from
          List.ext_getElem (by simp [K]) fun t ht1 _ => by
            have ht' : t < (scaffAtoms n).length := by simpa [K] using ht1
            simp [ds, List.getD_eq_getElem?_getD, ht']]
        dsimp only [scaffAtoms, vnpDScaffProd]; exact congrArg List.prod (List.map_map ..)
      have hmat : (fun idx : Fin ((permanentFamily R).numVars (m n)) => (σ n idx).eval ι y) =
          fun idx : Fin ((K + n) * (K + n)) =>
            let r := idx.1 / (K + n); let c := idx.1 % (K + n)
            if hr : r < K then if r = c then ds ⟨r, hr⟩ else 0 else if c < K then 0
            else if hr2 : r - K < n then if hc2 : c - K < n then B ⟨r - K, hr2⟩ ⟨c - K, hc2⟩ else 0 else 0 :=
        funext fun idx => by dsimp only [σ, ds, B]; split_ifs <;> first | rfl | simp [PProjAtom.eval]
      change (permanentFamily R).evalHom ι (K + n) _ = _
      rw [hmat, perm_blockDiag_eq ι ds B, hds_prod, vnpD_eval_eq_scaff_mul_perm ι n y]
      congr 1; congr 1; funext k; dsimp only [B]; split_ifs <;> rfl
  · classical
    let σ (n : Nat) (e : Fin ((clv18VNPDHFamily R).numVars n)) : PProjAtom R ((permanentFamily R).numVars n) :=
      if _ : 0 < n then
        if he : ∃ (i j : Fin n), e = dEdgeVar (vnpDNumV n) (vnpDU n j) (vnpDV n i) then
          .var (matEntryIdx n he.choose he.choose_spec.choose)
        else if _ : ∃ p ∈ vnpDScaffEdges n, e = dEdgeVar (vnpDNumV n) p.1 p.2 then .const 1 else .const 0
      else .const 0
    refine ⟨id, σ, ⟨1, 1, fun _ => by simp⟩, fun {S} _ ι n x => ?_⟩
    change (clv18VNPDHFamily R).evalHom ι n (fun j : Fin (vnpDNumV n * vnpDNumV n) => (σ n j).eval ι x) = _
    rw [vnpD_eval_eq_scaff_mul_perm ι n (fun j : Fin (vnpDNumV n * vnpDNumV n) => (σ n j).eval ι x)]
    by_cases hn : 0 < n
    · have hd_core_inj : ∀ {i₁ j₁ i₂ j₂ : Fin n}, dEdgeVar (vnpDNumV n) (vnpDU n j₁) (vnpDV n i₁) =
          dEdgeVar (vnpDNumV n) (vnpDU n j₂) (vnpDV n i₂) → i₁ = i₂ ∧ j₁ = j₂ := fun h => by
        rw [dEdgeVar_eq_iff] at h; have := congrArg Fin.val h.1; have := congrArg Fin.val h.2
        dsimp [vnpDU, vnpDV] at *; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hsc_ne_core : ∀ p ∈ vnpDScaffEdges n, ∀ i j : Fin n,
          dEdgeVar (vnpDNumV n) p.1 p.2 ≠ dEdgeVar (vnpDNumV n) (vnpDU n j) (vnpDV n i) := fun p hp i j heq => by
        rw [dEdgeVar_eq_iff] at heq; dsimp only [vnpDScaffEdges] at hp
        simp only [hn, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_finRange, true_and] at hp
        rcases heq with ⟨h1, h2⟩
        rcases hp with (((((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
          (try have hv1 := congrArg Fin.val h1) <;> (try have hv2 := congrArg Fin.val h2) <;>
          dsimp [vnpDX, vnpDY, vnpDU, vnpDV] at * <;> omega
      have hsc_one : vnpDScaffProd S n (fun j => (σ n j).eval ι x) = 1 := by
        unfold vnpDScaffProd; refine List.prod_eq_one fun s hs => ?_; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
        have hnot : ¬ ∃ (i j : Fin n), dEdgeVar (vnpDNumV n) p.1 p.2 =
            dEdgeVar (vnpDNumV n) (vnpDU n j) (vnpDV n i) := fun ⟨i, j, heq⟩ => hsc_ne_core p hp i j heq
        dsimp only [σ]; simp only [hn, ↓reduceDIte]
        split_ifs with h2 h3; exact absurd h2 hnot; simp [PProjAtom.eval]; exact absurd ⟨p, hp, rfl⟩ h3
      rw [hsc_one, one_mul]; congr 1; funext k; dsimp only [σ]
      let i : Fin n := ⟨k.1 / n, Nat.div_lt_of_lt_mul k.isLt⟩; let j : Fin n := ⟨k.1 % n, Nat.mod_lt _ hn⟩
      have hex : ∃ (i' j' : Fin n), dEdgeVar (vnpDNumV n) (vnpDU n j) (vnpDV n i) =
          dEdgeVar (vnpDNumV n) (vnpDU n j') (vnpDV n i') := ⟨i, j, rfl⟩
      simp only [hn, ↓reduceDIte]; split_ifs with hex'
      · have hpair := @hd_core_inj i j hex'.choose hex'.choose_spec.choose hex'.choose_spec.choose_spec
        simp only [PProjAtom.eval]; congr 1; refine Fin.ext ?_; dsimp only [matEntryIdx]
        rw [congrArg Fin.val hpair.2.symm, congrArg Fin.val hpair.1.symm, Nat.mul_comm (↑k / n) n]
        exact Nat.div_add_mod k.1 n
      · exact absurd hex hex'
      · exact absurd hex hex'
    · have hn0 : n = 0 := by omega
      subst hn0; simp [vnpDScaffProd, vnpDScaffEdges, permanentFamily, allPermFns, allFinFns, isSurjBool]
/-- **Theorem 26 (`CLV18`, `[CLV18-E6]` `VNP`-Completeness & `DH = IDH` of Directed Homomorphisms):**
Over every commutative ring `[CommRing R]`, `clv18VNPDHFamily R = clv18VNPIDHFamily R`, its
pattern graph `vnpDG n` has exact edge count `4n + 1 + 3 C(n, 2)` for `n ≥ 1`, its polynomial
equals `α_n · Perm_n`, it lies in `InVNP R`, it is `p`-projection bi-equivalent to
`permanentFamily R` (`≡_p`), and it is `IsVNPComplete R` under any
`IsVNPHard R (permanentFamily R)` premise. -/
theorem clv18_theorem26_vnp_dh_idh (R : Type) [CommRing R] :
    clv18VNPDHFamily R = clv18VNPIDHFamily R ∧
    (∀ n : Nat, (vnpDG n).edges.length = if n = 0 then 0 else 4 * n + 1 + 3 * (n * (n - 1) / 2)) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (y : Fin ((clv18VNPDHFamily R).numVars n) → S),
      (clv18VNPDHFamily R).evalHom ι n y = vnpDScaffProd S n y * (permanentFamily R).evalHom ι n (fun k =>
        if hn : 0 < n then y (dEdgeVar (vnpDNumV n) (vnpDU n ⟨k.1 % n, Nat.mod_lt _ hn⟩)
          (vnpDV n ⟨k.1 / n, Nat.div_lt_of_lt_mul k.isLt⟩)) else 0)) ∧
    InVNP R (clv18VNPDHFamily R) ∧ IsPPolyEquiv R (clv18VNPDHFamily R) (permanentFamily R) ∧
    (IsVNPHard R (permanentFamily R) → IsVNPComplete R (clv18VNPDHFamily R)) := by
  have heq := clv18_vnp_dh_equiv_perm R
  have hv : IsPolyBounded (clv18VNPDHFamily R).numVars := ⟨16, 2, fun n => by
    change vnpDNumV n * vnpDNumV n ≤ 16 * (n + 2) ^ 2
    have h1 : vnpDNumV n ≤ 4 * (n + 2) := by dsimp [vnpDNumV]; split_ifs <;> omega
    exact (Nat.mul_le_mul h1 h1).trans (le_of_eq (by ring))⟩
  have hin : InVNP R (clv18VNPDHFamily R) := inVNP_of_isPProjection hv heq.1 (permanent_in_vnp R)
  exact ⟨clv18_vnp_dh_eq_idh R, vnpDG_edges_len, fun {_S} _ ι n y => vnpD_eval_eq_scaff_mul_perm ι n y, hin, heq,
    fun hperm => ⟨hin, fun P hP => (hperm P hP).trans heq.2⟩⟩
/-! ## Section 4: Theorems 28–29 (`VBP` `[CLV18-E3]`) & Remark 31 (`VF` + Brent Balancing) -/
private theorem listSumFilterSplit' {S α : Type} [AddCommMonoid S] (xs : List α) (P P₁ P₂ : α → Bool) (f : α → S)
    (hsp : ∀ a ∈ xs, (P a = true ↔ P₁ a = true ∨ P₂ a = true) ∧ ¬ (P₁ a = true ∧ P₂ a = true)) :
    ((xs.filter P).map f).sum = ((xs.filter P₁).map f).sum + ((xs.filter P₂).map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have ha := hsp a List.mem_cons_self; have ih' := ih fun x hx => hsp x (List.mem_cons_of_mem _ hx)
      cases hPa : P a <;> cases hP1a : P₁ a <;> cases hP2a : P₂ a <;>
        simp only [List.filter_cons, hPa, hP1a, hP2a, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      · exact ih'
      · exfalso; exact Bool.false_ne_true (hPa.symm.trans (ha.1.mpr (Or.inr hP2a)))
      · exfalso; exact Bool.false_ne_true (hPa.symm.trans (ha.1.mpr (Or.inl hP1a)))
      · exfalso; exact ha.2 ⟨hP1a, hP2a⟩
      · exfalso; rcases ha.1.mp hPa with h | h
        · exact Bool.false_ne_true (hP1a.symm.trans h)
        · exact Bool.false_ne_true (hP2a.symm.trans h)
      · rw [ih', add_left_comm]
      · rw [ih', add_assoc]
      · exfalso; exact ha.2 ⟨hP1a, hP2a⟩
private theorem listSumOffset' {S : Type} [AddCommMonoid S] (V E w : Nat) (hVE : V + E ≤ w)
    (f : Fin w → S) (hf : ∀ a : Fin w, a.1 < V ∨ V + E ≤ a.1 → f a = 0) :
    ((List.finRange w).map f).sum = ((List.finRange E).map fun eid : Fin E => f ⟨V + eid.1, by omega⟩).sum := by
  have h1 : ((List.finRange w).map f).sum =
      ((List.finRange w).map fun a => if decide (V ≤ a.1 ∧ a.1 < V + E) then f a else 0).sum :=
    congrArg List.sum (List.map_congr_left fun a _ => by
      by_cases ha : V ≤ a.1 ∧ a.1 < V + E
      · rw [ite_true'' (decide_eq_true ha)]
      · rw [ite_false'' (by simp [ha])]; exact hf a (by omega))
  have hperm : ((List.finRange w).filter fun a => decide (V ≤ a.1 ∧ a.1 < V + E)).Perm
      ((List.finRange E).map fun eid : Fin E => (⟨V + eid.1, by omega⟩ : Fin w)) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange w).filter _) ((List.nodup_finRange E).map fun _ _ h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))).mpr fun a => by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      exact ⟨fun h => ⟨⟨a.1 - V, by omega⟩, Fin.ext (by dsimp; omega)⟩, fun ⟨eid, h⟩ =>
        by have h1' : a.1 = V + eid.1 := congrArg Fin.val h.symm; have := eid.isLt; exact ⟨by omega, by omega⟩⟩
  rw [h1, ← listSumFilter', list_sum_perm_eq hperm, List.map_map]; rfl
private theorem divModPairEq' {a b c d N : Nat} (hb : b < N) (hd : d < N) (h : a * N + b = c * N + d) :
    a = c ∧ b = d := by
  have hn : 0 < N := by omega
  have h1 := congrArg (· / N) h; have h2 := congrArg (· % N) h
  rw [Nat.mul_comm a N, Nat.mul_add_div hn, Nat.mul_comm c N, Nat.mul_add_div hn,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd] at h1
  rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mul_comm c N, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h2
  exact ⟨by omega, h2⟩
private def gridDP {S : Type} [CommRing S] (w : Nat) (edgeW : Nat → Fin w → Fin w → S) : Nat → Fin w → S
  | 0, a => if a.1 = 0 then 1 else 0
  | k + 1, b => ((List.finRange w).map fun a => gridDP w edgeW k a * edgeW k a b).sum
private def snocFinFun {k w : Nat} (f : Fin k → Fin w) (a : Fin w) (i : Fin (k + 1)) : Fin w :=
  if h : i.1 < k then f ⟨i.1, h⟩ else a
private theorem snocFinFun_inj {k w : Nat} :
    Function.Injective (fun p : (Fin k → Fin w) × Fin w => snocFinFun p.1 p.2) := by
  rintro ⟨f₁, a₁⟩ ⟨f₂, a₂⟩ heq
  exact Prod.ext (funext fun i => by simpa [snocFinFun, i.isLt] using congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩)
    (by simpa [snocFinFun] using congrFun heq ⟨k, Nat.lt_succ_self k⟩)
private theorem allFinFns_perm_snoc (k w : Nat) :
    (allFinFns (k + 1) w).Perm
      ((List.finRange w).flatMap fun a => (allFinFns k w).map fun f => snocFinFun f a) := by
  have h1 := allFinFns_mem_and_nodup (k + 1) w; have hk := allFinFns_mem_and_nodup k w
  have hnd : ((List.finRange w).flatMap fun a => (allFinFns k w).map fun f => snocFinFun f a).Nodup :=
    List.nodup_flatMap.mpr ⟨fun a _ => hk.2.map fun f₁ f₂ h => (Prod.ext_iff.mp
        (@snocFinFun_inj k w (f₁, a) (f₂, a) h)).1,
      (List.nodup_finRange w).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => List.disjoint_left.mpr fun _ hf1 hf2 => by
        simp only [List.mem_map] at hf1 hf2; obtain ⟨f₁, _, rfl⟩ := hf1; obtain ⟨f₂, _, heq⟩ := hf2
        exact hne (Prod.ext_iff.mp (@snocFinFun_inj k w (f₂, a₂) (f₁, a₁) heq)).2.symm⟩
  refine (List.perm_ext_iff_of_nodup h1.2 hnd).mpr fun g => ?_
  simp only [h1.1 g, true_iff, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  refine ⟨g ⟨k, Nat.lt_succ_self k⟩, fun i => g ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, hk.1 _, funext fun i => ?_⟩
  dsimp only [snocFinFun]
  split_ifs with hlt <;> [rfl; exact congrArg g (Fin.ext (by have := i.isLt; dsimp only; omega))]
private def extSeq {w : Nat} (hw : 0 < w) (k : Nat) (f : Fin k → Fin w) (b : Fin w) (t : Nat) : Fin w :=
  if _ : t = 0 then ⟨0, hw⟩ else if h : t ≤ k then f ⟨t - 1, by omega⟩ else b
private theorem finRange_succ_last_map {α : Type} (n : Nat) (g : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map g =
      (List.finRange n).map (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) ++ [g ⟨n, Nat.lt_succ_self n⟩] :=
  List.ext_getElem (by simp) fun t ht1 _ => by
    simp only [List.length_map, List.length_finRange] at ht1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
    by_cases htn : t < n
    · simp only [htn, ↓reduceDIte]; rfl
    · simp only [htn, ↓reduceDIte, List.getElem_singleton]; congr 1
      exact Fin.ext (by simp only [Fin.val_cast]; omega)
private theorem gridDP_eq_sum_allFinFns_aux {S : Type} [CommRing S] (w : Nat) (hw : 0 < w)
    (edgeW : Nat → Fin w → Fin w → S) : ∀ (k : Nat) (b : Fin w), gridDP w edgeW (k + 1) b =
      ((allFinFns k w).map fun f =>
        ((List.finRange (k + 1)).map fun t => edgeW t.1 (extSeq hw k f b t.1) (extSeq hw k f b (t.1 + 1))).prod).sum
  | 0, b => by
      have hm : ((List.finRange w).map fun a : Fin w => (if a.1 = 0 then (1 : S) else 0) * edgeW 0 a b) =
          (List.finRange w).map fun a : Fin w => if a = ⟨0, hw⟩ then edgeW 0 ⟨0, hw⟩ b else 0 :=
        List.map_congr_left fun a _ => by
          by_cases ha : a.1 = 0
          · have h0 : a = ⟨0, hw⟩ := Fin.ext ha; subst h0; simp
          · rw [ite_false'' ha, ite_false'' (fun h => ha (congrArg Fin.val h)), zero_mul]
      conv_lhs => simp only [gridDP]
      rw [hm, listSumIteSingle' (List.nodup_finRange w) ⟨0, hw⟩ (List.mem_finRange _)]
      simp [allFinFns, finRange_succ_last_map 0, extSeq]
  | k + 1, b => by
      conv_lhs => unfold gridDP
      rw [list_sum_perm_eq (allFinFns_perm_snoc k w), listSumFlatMap']
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      rw [gridDP_eq_sum_allFinFns_aux w hw edgeW k a, List.map_map, listSumMul']
      refine congrArg List.sum (List.map_congr_left fun f _ => ?_); dsimp only [Function.comp_def]
      rw [finRange_succ_last_map (k + 1), List.prod_append, List.prod_singleton]
      have hlast : extSeq hw (k + 1) (snocFinFun f a) b (k + 1) = a ∧
          extSeq hw (k + 1) (snocFinFun f a) b (k + 1 + 1) = b :=
        ⟨by dsimp [extSeq, snocFinFun]; split_ifs <;> omega, by dsimp [extSeq]; split_ifs <;> omega⟩
      rw [hlast.1, hlast.2]; congr 1; congr 1; refine List.map_congr_left fun t _ => ?_; have ht := t.isLt
      have hs : ∀ s ≤ k + 1, extSeq hw (k + 1) (snocFinFun f a) b s = extSeq hw k f a s := fun s _ => by
        dsimp only [extSeq, snocFinFun]; split_ifs <;> first | rfl | omega
      rw [hs t.1 (by omega), hs (t.1 + 1) (by omega)]
private def gridSlotPath {w : Nat} (hw : 0 < w) (L : Nat) (f : Fin (L - 1) → Fin w) (t : Nat) : Fin w :=
  if _ : t = 0 then ⟨0, hw⟩ else if h : t < L then f ⟨t - 1, by omega⟩ else ⟨0, hw⟩
private theorem gridDP_eq_sum_allFinFns {S : Type} [CommRing S] {w L : Nat} (hw : 0 < w) (hL : 0 < L)
    (edgeW : Nat → Fin w → Fin w → S) : gridDP w edgeW L ⟨0, hw⟩ = ((allFinFns (L - 1) w).map fun f =>
      ((List.finRange L).map fun t =>
        edgeW t.1 (gridSlotPath hw L f t.1) (gridSlotPath hw L f (t.1 + 1))).prod).sum := by
  rw [show L = (L - 1) + 1 from (Nat.sub_add_cancel hL).symm, gridDP_eq_sum_allFinFns_aux w hw edgeW (L - 1) ⟨0, hw⟩]
  refine congrArg List.sum (List.map_congr_left fun f _ => congrArg List.prod (List.map_congr_left fun t _ => ?_))
  have hc : ∀ s, extSeq hw (L - 1) f ⟨0, hw⟩ s = gridSlotPath hw (L - 1 + 1) f s := fun s => by
    dsimp only [extSeq, gridSlotPath]; split_ifs <;> first | rfl | omega
  rw [hc t.1, hc (t.1 + 1)]
private def pProjToABPLabel {R : Type} {N : Nat} : PProjAtom R N → ABPLabel R N
  | .const c => .const c | .var i => .var i
private def gridDPToABP {R : Type} {N : Nat} (w L : Nat)
    (edgeAtom : Nat → Fin w → Fin w → PProjAtom R N) (scaffAtoms : List (PProjAtom R N)) : ABP R N :=
  let K := scaffAtoms.length
  let scaffEdges := (List.finRange K).map fun i => ⟨i.1, i.1 + 1, pProjToABPLabel (scaffAtoms[i.1]'i.isLt)⟩
  let gridEdges := (List.finRange L).flatMap fun t => (List.finRange w).flatMap fun a => (List.finRange w).map fun b =>
    ⟨K + t.1 * w + a.1, K + (t.1 + 1) * w + b.1, pProjToABPLabel (edgeAtom t.1 a b)⟩
  ⟨K + (L + 1) * w, 0, K + L * w, scaffEdges ++ gridEdges⟩
private theorem gridDPToABP_wf_and_eval {R S : Type} [CommRing R] [CommRing S] {N w L : Nat}
    (hw : 0 < w) (edgeAtom : Nat → Fin w → Fin w → PProjAtom R N) (scaffAtoms : List (PProjAtom R N))
    (ι : R →+* S) (x : Fin N → S) : (gridDPToABP w L edgeAtom scaffAtoms).WellFormed = true ∧
    (gridDPToABP w L edgeAtom scaffAtoms).size ≤
      scaffAtoms.length + (L + 1) * w + (scaffAtoms.length + L * (w * w)) + 1 ∧
    (gridDPToABP w L edgeAtom scaffAtoms).evalRing ι x =
      (scaffAtoms.map (PProjAtom.eval ι x)).prod * gridDP w (fun t a b => (edgeAtom t a b).eval ι x) L ⟨0, hw⟩ := by
  let A := gridDPToABP w L edgeAtom scaffAtoms; let K := scaffAtoms.length
  let se : List (ABPEdge R N) := (List.finRange K).map fun i => ⟨i.1, i.1 + 1, pProjToABPLabel (scaffAtoms[i.1]'i.isLt)⟩
  let ge : List (ABPEdge R N) := (List.finRange L).flatMap fun t => (List.finRange w).flatMap fun a =>
    (List.finRange w).map fun b => ⟨K + t.1 * w + a.1, K + (t.1 + 1) * w + b.1, pProjToABPLabel (edgeAtom t.1 a b)⟩
  have hLw : 1 ≤ (L + 1) * w := Nat.mul_pos (by omega) hw
  have hwf_es : ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := fun e he => by
    simp only [A, gridDPToABP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with ⟨i, rfl⟩ | ⟨t, a, b, rfl⟩
    · have hi := i.isLt; exact ⟨Nat.lt_succ_self _, by change i.1 + 1 < K + (L + 1) * w; omega⟩
    · have := a.isLt; have := b.isLt; have := Nat.mul_le_mul_right w (by omega : t.1 + 2 ≤ L + 1)
      exact ⟨by change K + t.1 * w + a.1 < K + (t.1 + 1) * w + b.1; nlinarith,
        by change K + (t.1 + 1) * w + b.1 < K + (L + 1) * w; nlinarith⟩
  have hwf : A.WellFormed = true := by
    simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨by change 0 < K + (L + 1) * w; omega,
      by change K + L * w < K + (L + 1) * w; rw [Nat.add_mul, Nat.one_mul]; omega⟩, hwf_es⟩
  have hsz : A.size ≤ K + (L + 1) * w + (K + L * (w * w)) + 1 := by
    dsimp only [A, gridDPToABP, ABP.size]
    simp only [List.length_append, List.length_flatMap, List.length_map, List.length_finRange, list_map_const_sum]
    exact le_refl _
  refine ⟨hwf, hsz, ?_⟩; let vs := evalABPVerts A.src A.edges ι x A.numVerts
  have hwf_u : ∀ e ∈ A.edges, e.u < e.v := fun e he => (hwf_es e he).1
  have hp_lbl : ∀ a : PProjAtom R N, (pProjToABPLabel a).eval ι x = a.eval ι x := fun a => by cases a <;> rfl
  have hsplit : ∀ (f : ABPEdge R N → S), (A.edges.map f).sum = (se.map f).sum + (ge.map f).sum :=
    fun f => by rw [show A.edges = se ++ ge from rfl, List.map_append, List.sum_append]
  have hscaff : ∀ k (hk : k ≤ K), vs.getD k 0 = ((scaffAtoms.take k).map (PProjAtom.eval ι x)).prod := fun k => by
    induction k with
    | zero =>
        intro _; have hnil : (A.edges.filter fun e => e.v == 0) = [] :=
          List.filter_eq_nil_iff.mpr fun e he => by have := (hwf_es e he).1; simp only [beq_iff_eq]; omega
        change vs.getD 0 0 = 1
        rw [evalABPVerts_getD_step' A.src A.edges hwf_u ι x (by change 0 < K + (L + 1) * w; omega),
          hnil, List.map_nil, List.sum_nil, add_zero]; rfl
    | succ k ih =>
        intro hk
        rw [evalABPVerts_getD_step' A.src A.edges hwf_u ι x (by change k + 1 < K + (L + 1) * w; omega),
          ite_false'' (by change k + 1 ≠ 0; omega), zero_add, listSumFilter', hsplit]
        have hzg : (ge.map fun e => if (e.v == k + 1) then vs.getD e.u 0 * e.label.eval ι x else 0).sum = 0 :=
          List.sum_eq_zero fun z hz => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
            simp only [ge, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
            obtain ⟨t, a, b, rfl⟩ := he; have := Nat.mul_pos (by omega : 0 < t.1 + 1) hw
            simp [show K + (t.1 + 1) * w + b.1 ≠ k + 1 by omega]
        rw [hzg, add_zero]; dsimp only [se]; rw [List.map_map]; dsimp only [Function.comp_def]
        have hs1 : ((List.finRange K).map fun i : Fin K => if (i.1 + 1 == k + 1) then
              vs.getD i.1 0 * (pProjToABPLabel (scaffAtoms[i.1]'i.isLt)).eval ι x else 0) =
            (List.finRange K).map fun i : Fin K => if i = ⟨k, hk⟩ then
              ((scaffAtoms.take k).map (PProjAtom.eval ι x)).prod * (scaffAtoms[k]'hk).eval ι x else 0 :=
          List.map_congr_left fun i _ => by
            by_cases hi : i.1 = k
            · have heq : i = ⟨k, hk⟩ := Fin.ext hi; subst heq
              rw [beq_self_eq_true, ite_true'' rfl, ite_true'' rfl, hp_lbl, ih (Nat.le_of_lt hk)]
            · rw [ite_false'' (by simp only [beq_iff_eq]; omega), ite_false'' (fun h => hi (congrArg Fin.val h))]
        rw [hs1, listSumIteSingle' (List.nodup_finRange K) ⟨k, hk⟩ (List.mem_finRange _),
          List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton]
  have hscaff_full : vs.getD K 0 = (scaffAtoms.map (PProjAtom.eval ι x)).prod := by
    have h := hscaff K (le_refl K); rw [show K = scaffAtoms.length from rfl, List.take_length] at h; exact h
  have hgrid : ∀ t (ht : t ≤ L) (b : Fin w), vs.getD (K + t * w + b.1) 0 =
      (scaffAtoms.map (PProjAtom.eval ι x)).prod * gridDP w (fun t a b => (edgeAtom t a b).eval ι x) t b := fun t => by
    induction t with
    | zero =>
        intro _ b; simp only [Nat.zero_mul, Nat.add_zero]; conv_rhs => unfold gridDP
        by_cases hb0 : b.1 = 0
        · simp only [hb0, Nat.add_zero, ↓reduceIte, mul_one, hscaff_full]
        · have hnil : (A.edges.filter fun e => e.v == K + b.1) = [] := List.filter_eq_nil_iff.mpr fun e he => by
            simp only [A, gridDPToABP, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_finRange, true_and] at he
            rcases he with ⟨i, rfl⟩ | ⟨t', _, _, rfl⟩
            · have := i.isLt; simp only [beq_iff_eq]; omega
            · have := Nat.le_mul_of_pos_left w (by omega : 0 < t'.1 + 1); have := b.isLt; simp only [beq_iff_eq]; omega
          have hltb : K + b.1 < A.numVerts := by change K + b.1 < K + (L + 1) * w; have := b.isLt; nlinarith
          rw [evalABPVerts_getD_step' A.src A.edges hwf_u ι x hltb, ite_false'' (by change K + b.1 ≠ 0; omega),
            zero_add, hnil, List.map_nil, List.sum_nil, ite_false'' hb0, mul_zero]
    | succ t ih =>
        intro ht b; have htL : t < L := by omega
        have hlt : K + (t + 1) * w + b.1 < A.numVerts := by
          have := b.isLt; have := Nat.mul_le_mul_right w (by omega : t + 2 ≤ L + 1)
          change K + (t + 1) * w + b.1 < K + (L + 1) * w; nlinarith
        have htw : 1 ≤ (t + 1) * w := Nat.mul_pos (by omega : 0 < t + 1) hw
        rw [evalABPVerts_getD_step' A.src A.edges hwf_u ι x hlt,
          ite_false'' (by change K + (t + 1) * w + b.1 ≠ 0; omega), zero_add, listSumFilter', hsplit]
        have hzs : (se.map fun e =>
            if (e.v == K + (t + 1) * w + b.1) then vs.getD e.u 0 * e.label.eval ι x else 0).sum = 0 :=
          List.sum_eq_zero fun z hz => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz; obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
            have := i.isLt; simp [show i.1 + 1 ≠ K + (t + 1) * w + b.1 by omega]
        rw [hzs, zero_add]; dsimp only [ge]; rw [listSumFlatMap']
        have ht_sum : ((List.finRange L).map fun t' : Fin L => (((List.finRange w).flatMap fun a =>
              (List.finRange w).map fun b' => (⟨K + t'.1 * w + a.1, K + (t'.1 + 1) * w + b'.1,
                pProjToABPLabel (edgeAtom t'.1 a b')⟩ : ABPEdge R N)).map
              fun e => if (e.v == K + (t + 1) * w + b.1) then vs.getD e.u 0 * e.label.eval ι x else 0).sum) =
            (List.finRange L).map fun t' : Fin L => if t' = ⟨t, htL⟩ then
              ((List.finRange w).map fun a : Fin w =>
                vs.getD (K + t * w + a.1) 0 * (edgeAtom t a b).eval ι x).sum else 0 :=
          List.map_congr_left fun t' _ => by
            rw [listSumFlatMap']; by_cases htt : t'.1 = t
            · rw [show t' = ⟨t, htL⟩ from Fin.ext htt, ite_true'' rfl]; dsimp only
              refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
              rw [List.map_map]; dsimp only [Function.comp_def]
              have hm : ((List.finRange w).map fun b' : Fin w => if ((K + (t + 1) * w + b'.1 ==
                    K + (t + 1) * w + b.1)) then vs.getD (K + t * w + a.1) 0 *
                      (pProjToABPLabel (edgeAtom t a b')).eval ι x else 0) =
                  (List.finRange w).map fun b' : Fin w =>
                    if b' = b then vs.getD (K + t * w + a.1) 0 * (edgeAtom t a b).eval ι x else 0 :=
                List.map_congr_left fun b' _ => by
                  by_cases hbb : b' = b
                  · subst hbb; simp [hp_lbl]
                  · simp only [beq_iff_eq, Nat.add_left_cancel_iff]
                    rw [ite_false'' (fun h => hbb (Fin.ext h)), ite_false'' hbb]
              rw [hm, listSumIteSingle' (List.nodup_finRange w) b (List.mem_finRange b)]
            · rw [ite_false'' (fun h => htt (congrArg Fin.val h))]
              refine List.sum_eq_zero fun z hz => by
                obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; refine List.sum_eq_zero fun z2 hz2 => by
                  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz2; obtain ⟨b', _, rfl⟩ := List.mem_map.mp he
                  have hdm := @divModPairEq' (t'.1 + 1) b'.1 (t + 1) b.1 w b'.isLt b.isLt
                  simp [show K + (t'.1 + 1) * w + b'.1 ≠ K + (t + 1) * w + b.1 by
                    intro h; exact htt (by have := hdm (by omega : (t'.1 + 1) * w + b'.1 = (t + 1) * w + b.1); omega)]
        rw [ht_sum, listSumIteSingle' (List.nodup_finRange L) ⟨t, htL⟩ (List.mem_finRange _)]
        conv_rhs => unfold gridDP
        rw [list_mul_sum]; exact congrArg List.sum (List.map_congr_left fun a _ => by rw [ih (by omega) a, mul_assoc])
  dsimp only [ABP.evalRing]; change vs.getD (K + L * w) 0 = _; simpa using hgrid L (le_refl L) ⟨0, hw⟩
private def abpEdgeAtomW1 {R : Type} [CommRing R] {N : Nat} : ABPLabel R N → PProjAtom R N
  | .const c => .const c | .var _ => .const 1 | .scaleVar c _ => .const c
private def abpEdgeAtomW2 {R : Type} [CommRing R] {N : Nat} : ABPLabel R N → PProjAtom R N
  | .const _ => .const 1 | .var i => .var i | .scaleVar _ i => .var i
private def abpToGridAtom {R : Type} [CommRing R] {N : Nat} (A : ABP R N) (t a b : Nat) : PProjAtom R N :=
  let V := A.numVerts; let E := A.edges.length
  if t = 0 then if a = 0 ∧ b = A.src then .const 1 else .const 0
  else if t ≤ 2 * V then
    let u := (t - 1) / 2
    if (t - 1) % 2 = 0 then
      if a < V ∧ a = b then .const 1 else if hb : V ≤ b ∧ b < V + E then
        let e := A.edges[b - V]'(by omega); if e.u = u ∧ a = u then abpEdgeAtomW1 e.label else .const 0
      else .const 0
    else
      if b < V ∧ a = b then .const 1 else if ha : V ≤ a ∧ a < V + E then
        let e := A.edges[a - V]'(by omega); if e.u = u ∧ e.v = b then abpEdgeAtomW2 e.label else .const 0
      else .const 0
  else if t = 2 * V + 1 then if a = A.snk ∧ b = 0 then .const 1 else .const 0
  else if a = 0 ∧ b = 0 then .const 1 else .const 0
private theorem abpToGridAtom_zero {R : Type} [CommRing R] {N : Nat} (A : ABP R N) (a b : Nat) :
    abpToGridAtom A 0 a b = if a = 0 ∧ b = A.src then .const 1 else .const 0 := rfl
private theorem abpToGridAtom_even {R : Type} [CommRing R] {N : Nat} (A : ABP R N) {u : Nat} (hu : u < A.numVerts)
    (a b : Nat) : abpToGridAtom A (2 * u + 1) a b = if a < A.numVerts ∧ a = b then .const 1
      else if hb : A.numVerts ≤ b ∧ b < A.numVerts + A.edges.length then
        if (A.edges[b - A.numVerts]'(by omega)).u = u ∧ a = u then
          abpEdgeAtomW1 (A.edges[b - A.numVerts]'(by omega)).label else .const 0
      else .const 0 := by
  dsimp only [abpToGridAtom]
  rw [ite_false'' (by omega), ite_true'' (by omega), ite_true'' (by omega), show (2 * u + 1 - 1) / 2 = u by omega]
private theorem abpToGridAtom_odd {R : Type} [CommRing R] {N : Nat} (A : ABP R N) {u : Nat} (hu : u < A.numVerts)
    (a b : Nat) : abpToGridAtom A (2 * u + 2) a b = if b < A.numVerts ∧ a = b then .const 1
      else if ha : A.numVerts ≤ a ∧ a < A.numVerts + A.edges.length then
        if (A.edges[a - A.numVerts]'(by omega)).u = u ∧ (A.edges[a - A.numVerts]'(by omega)).v = b then
          abpEdgeAtomW2 (A.edges[a - A.numVerts]'(by omega)).label else .const 0
      else .const 0 := by
  dsimp only [abpToGridAtom]
  rw [ite_false'' (by omega), ite_true'' (by omega), ite_false'' (by omega), show (2 * u + 2 - 1) / 2 = u by omega]
private theorem abpToGridAtom_snk {R : Type} [CommRing R] {N : Nat} (A : ABP R N) (a b : Nat) :
    abpToGridAtom A (2 * A.numVerts + 1) a b = if a = A.snk ∧ b = 0 then .const 1 else .const 0 := by
  dsimp only [abpToGridAtom]; rw [ite_false'' (by omega), ite_false'' (by omega), ite_true'' rfl]
private theorem abpToGridAtom_pad {R : Type} [CommRing R] {N : Nat} (A : ABP R N) (d a b : Nat) :
    abpToGridAtom A (2 * A.numVerts + 2 + d) a b = if a = 0 ∧ b = 0 then .const 1 else .const 0 := by
  dsimp only [abpToGridAtom]; rw [ite_false'' (by omega), ite_false'' (by omega), ite_false'' (by omega)]
private theorem abpToGrid_eval {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (A : ABP R N) (hwf : A.WellFormed = true) (w L : Nat) (hw : A.numVerts + A.edges.length + 1 ≤ w)
    (hL : 2 * A.numVerts + 2 ≤ L) (ι : R →+* S) (x : Fin N → S) :
    gridDP w (fun t a b => (abpToGridAtom A t a.1 b.1).eval ι x) L ⟨0, by omega⟩ = A.evalRing ι x := by
  have hw_pos : 0 < w := by omega
  let edgeW : Nat → Fin w → Fin w → S := fun t a b => (abpToGridAtom A t a.1 b.1).eval ι x
  have hwf_p : A.src < A.numVerts ∧ A.snk < A.numVerts ∧ ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := by
    simp only [ABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwf
    exact ⟨hwf.1.1, hwf.1.2, hwf.2⟩
  have hwf_u : ∀ e ∈ A.edges, e.u < e.v := fun e he => (hwf_p.2.2 e he).1
  let vs := evalABPVerts A.src A.edges ι x A.numVerts
  have hw_mul : ∀ l : ABPLabel R N, (abpEdgeAtomW1 l).eval ι x * (abpEdgeAtomW2 l).eval ι x = l.eval ι x :=
    fun l => by cases l <;> simp [abpEdgeAtomW1, abpEdgeAtomW2, PProjAtom.eval, ABPLabel.eval]
  have hstep_single : ∀ k (b target : Fin w) (val : S),
      (∀ a : Fin w, gridDP w edgeW k a * edgeW k a b = if a = target then val else 0) →
      gridDP w edgeW (k + 1) b = val := fun k b target val h => by
    conv_lhs => unfold gridDP
    rw [List.map_congr_left fun a _ => h a, listSumIteSingle' (List.nodup_finRange w) target (List.mem_finRange _)]
  have h1 : ∀ b : Fin w, gridDP w edgeW 1 b = if b.1 = A.src then 1 else 0 := fun b =>
    hstep_single 0 b ⟨0, hw_pos⟩ _ fun a => by
      by_cases ha : a.1 = 0
      · rw [show a = ⟨0, hw_pos⟩ from Fin.ext ha]; dsimp only [edgeW, gridDP]; rw [abpToGridAtom_zero]
        by_cases hb : b.1 = A.src <;> simp [hb, PProjAtom.eval]
      · dsimp only [gridDP]; rw [ite_false'' ha, zero_mul, ite_false'' (fun h => ha (congrArg Fin.val h))]
  have hinv : ∀ u (hu : u ≤ A.numVerts) (q : Fin w), q.1 < A.numVerts →
      gridDP w edgeW (2 * u + 1) q = if q.1 < u then vs.getD q.1 0
        else (if q.1 = A.src then 1 else 0) + ((A.edges.filter fun e => decide (e.u < u) && (e.v == q.1)).map
          fun e => vs.getD e.u 0 * e.label.eval ι x).sum :=
    fun u => by induction u with
    | zero => intro _ q _; simp [h1 q]
    | succ u ih =>
        intro hu q hqV; have huV : u < A.numVerts := by omega
        have huw : u < w := by omega
        have hstep_u : gridDP w edgeW (2 * u + 1) ⟨u, huw⟩ = vs.getD u 0 := by
          rw [ih (by omega) ⟨u, huw⟩ huV, ite_false'' (Nat.lt_irrefl u)]
          dsimp only [vs]; rw [evalABPVerts_getD_step' A.src A.edges hwf_u ι x huV]; congr 1
          refine congrArg List.sum (congrArg (List.map _) (List.filter_congr fun (e : ABPEdge R N) he => ?_))
          by_cases hv : e.v == u
          · simp [hv, (beq_iff_eq.mp hv) ▸ hwf_u e he]
          · simp [hv]
        have hmid_lt : ∀ a : Fin w, a.1 < A.numVerts → gridDP w edgeW (2 * u + 2) a = gridDP w edgeW (2 * u + 1) a :=
          fun a haV => hstep_single (2 * u + 1) a a _ fun c => by
            dsimp only [edgeW]; rw [abpToGridAtom_even A huV]; by_cases hca : c = a
            · subst hca; simp [haV, PProjAtom.eval]
            · rw [ite_false'' (fun h => hca (Fin.ext h.2)), dite_eq_right_of_eq_false (eq_false (by omega)),
                ite_false'' hca]; simp [PProjAtom.eval]
        have hmid_edge : ∀ (eid : Fin A.edges.length), let e := A.edges[eid.1]'eid.isLt
            gridDP w edgeW (2 * u + 2) ⟨A.numVerts + eid.1, by have := eid.isLt; omega⟩ =
              if e.u = u then vs.getD u 0 * (abpEdgeAtomW1 e.label).eval ι x else 0 := fun eid =>
          hstep_single (2 * u + 1) ⟨A.numVerts + eid.1, by have := eid.isLt; omega⟩ ⟨u, huw⟩ _ fun c => by
            have heid := eid.isLt; dsimp only [edgeW]; rw [abpToGridAtom_even A huV,
              dite_eq_left_of_eq_true (eq_true (⟨by omega, by omega⟩ : A.numVerts ≤ _ ∧ _ < A.numVerts + _))]
            by_cases hcu : c = ⟨u, huw⟩
            · subst hcu; rw [ite_false'' (by omega : ¬ (u < A.numVerts ∧ u = A.numVerts + eid.1)), ite_true'' rfl]
              simp only [Nat.add_sub_cancel_left]; by_cases heu : (A.edges[eid.1]'heid).u = u
              · rw [ite_true'' ⟨heu, True.intro⟩, ite_true'' heu, hstep_u]
              · rw [ite_false'' fun h => heu h.1, ite_false'' heu]; simp [PProjAtom.eval]
            · have hc1 : c.1 ≠ u := fun h => hcu (Fin.ext h)
              rw [ite_false'' (by omega : ¬ (c.1 < A.numVerts ∧ c.1 = A.numVerts + eid.1)), ite_false'' hcu,
                ite_false'' fun h => hc1 h.2]; simp [PProjAtom.eval]
        have hstep_q : gridDP w edgeW (2 * (u + 1) + 1) q = gridDP w edgeW (2 * u + 1) q +
            ((A.edges.filter fun e => decide (e.u = u) && (e.v == q.1)).map
              fun e => vs.getD u 0 * e.label.eval ι x).sum := by
          rw [show 2 * (u + 1) + 1 = (2 * u + 2) + 1 by omega]; conv_lhs => unfold gridDP
          have hmain : ((List.finRange w).map fun a : Fin w => gridDP w edgeW (2 * u + 2) a * edgeW (2 * u + 2) a q) =
              (List.finRange w).map fun a : Fin w => (if a = q then gridDP w edgeW (2 * u + 1) q else 0) +
                if h : A.numVerts ≤ a.1 ∧ a.1 < A.numVerts + A.edges.length then
                  let e := A.edges[a.1 - A.numVerts]'(by omega)
                  if e.u = u ∧ e.v = q.1 then vs.getD u 0 * e.label.eval ι x else 0 else 0 :=
            List.map_congr_left fun a _ => by
              dsimp only [edgeW]; rw [abpToGridAtom_odd A huV]; by_cases haq : a = q
              · subst haq; have hnot : ¬ (A.numVerts ≤ a.1 ∧ a.1 < A.numVerts + A.edges.length) := by omega
                simp only [hqV, true_and, ↓reduceIte, PProjAtom.eval, map_one, mul_one, hnot, ↓reduceDIte, add_zero]
                exact hmid_lt a hqV
              · rw [ite_false'' (fun h => haq (Fin.ext h.2) : ¬ (q.1 < A.numVerts ∧ a.1 = q.1)), ite_false'' haq]
                by_cases ha : A.numVerts ≤ a.1 ∧ a.1 < A.numVerts + A.edges.length
                · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha), zero_add]
                  let eid : Fin A.edges.length := ⟨a.1 - A.numVerts, by omega⟩
                  by_cases heuv : (A.edges[eid.1]'eid.isLt).u = u ∧ (A.edges[eid.1]'eid.isLt).v = q.1
                  · have hge := hmid_edge eid; dsimp only at hge
                    rw [show (⟨A.numVerts + eid.1, by have := eid.isLt; omega⟩ : Fin w) = a from
                      Fin.ext (by dsimp [eid]; omega)] at hge
                    simp only [eid] at heuv hge ⊢
                    rw [ite_true'' heuv, ite_true'' heuv, hge, ite_true'' heuv.1, mul_assoc, hw_mul]
                  · simp only [eid] at heuv ⊢; rw [ite_false'' heuv, ite_false'' heuv]; simp [PProjAtom.eval]
                · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false ha)]
                  simp [PProjAtom.eval]
          rw [hmain, listSumAdd', listSumIteSingle' (List.nodup_finRange w) q (List.mem_finRange q)]; congr 1
          rw [listSumOffset' A.numVerts A.edges.length w (by omega) _
            fun a ha => by split_ifs with h; exact absurd h (by omega); rfl, listSumFilter']
          congr 1; exact List.ext_getElem (by simp) fun t ht _ => by
            simp only [List.length_map, List.length_finRange] at ht
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
            rw [dite_eq_left_of_eq_true (eq_true (by omega :
              A.numVerts ≤ A.numVerts + t ∧ A.numVerts + t < A.numVerts + A.edges.length))]
            simp only [Nat.add_sub_cancel_left]
            by_cases h1' : A.edges[t].u = u <;> by_cases h2' : A.edges[t].v = q.1 <;> simp [h1', h2']
        have hnil : q.1 ≤ u → (A.edges.filter fun e => decide (e.u = u) && (e.v == q.1)) = [] := fun hle =>
          List.filter_eq_nil_iff.mpr fun (e : ABPEdge R N) he => by
            have := hwf_u e he; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; intro ⟨_, _⟩; omega
        rw [hstep_q, ih (by omega) q hqV]; rcases Nat.lt_trichotomy q.1 u with hqlt | hqeq | hqgt
        · rw [ite_true'' hqlt, ite_true'' (Nat.lt_trans hqlt (Nat.lt_succ_self u)), hnil hqlt.le]; simp
        · rw [ite_false'' (by omega : ¬ q.1 < u), ite_true'' (by omega : q.1 < u + 1), hnil hqeq.le]
          simp only [List.map_nil, List.sum_nil, add_zero]
          conv_rhs => dsimp only [vs]; rw [evalABPVerts_getD_step' A.src A.edges hwf_u ι x hqV]
          congr 1; refine congrArg List.sum (congrArg (List.map _) (List.filter_congr fun (e : ABPEdge R N) he => ?_))
          by_cases hv : e.v == q.1
          · simp [hv, (by have := hwf_u e he; have := beq_iff_eq.mp hv; omega : e.u < u)]
          · simp [hv]
        · rw [ite_false'' (by omega : ¬ q.1 < u), ite_false'' (by omega : ¬ q.1 < u + 1), add_assoc]; congr 1
          rw [show ((A.edges.filter fun e => decide (e.u = u) && (e.v == q.1)).map
                fun e => vs.getD u 0 * e.label.eval ι x) =
              (A.edges.filter fun e => decide (e.u = u) && (e.v == q.1)).map
                fun e => vs.getD e.u 0 * e.label.eval ι x from List.map_congr_left fun e he => by
              simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at he; rw [he.2.1]]
          symm; refine listSumFilterSplit' A.edges _ _ _ _ fun (e : ABPEdge R N) _ => ?_
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; by_cases hv : e.v = q.1
          · exact ⟨⟨fun h => if hlt : e.u < u then Or.inl ⟨hlt, hv⟩ else Or.inr ⟨by omega, hv⟩,
              by rintro (h | h) <;> exact ⟨by omega, hv⟩⟩, fun ⟨_, _⟩ => by omega⟩
          · simp [hv]
  suffices hpad : ∀ d : Nat, gridDP w edgeW (2 * A.numVerts + 2 + d) ⟨0, hw_pos⟩ = A.evalRing ι x by
    rw [show L = 2 * A.numVerts + 2 + (L - (2 * A.numVerts + 2)) by omega]; exact hpad _
  intro d; induction d with
  | zero =>
      have hsnkw : A.snk < w := by have := hwf_p.2.1; omega
      have hsnk_eq : gridDP w edgeW (2 * A.numVerts + 1) ⟨A.snk, hsnkw⟩ = vs.getD A.snk 0 := by
        rw [hinv A.numVerts (le_refl A.numVerts) ⟨A.snk, hsnkw⟩ hwf_p.2.1, ite_true'' hwf_p.2.1]
      exact hstep_single (2 * A.numVerts + 1) ⟨0, hw_pos⟩ ⟨A.snk, hsnkw⟩ _ fun a => by
        dsimp only [edgeW]; rw [abpToGridAtom_snk]
        by_cases ha : a = ⟨A.snk, hsnkw⟩
        · subst ha; rw [ite_true'' rfl, hsnk_eq, ite_true'' ⟨rfl, rfl⟩, PProjAtom.eval, map_one, mul_one]; rfl
        · rw [ite_false'' (fun h => ha (Fin.ext h.1) : ¬ (a.1 = A.snk ∧ (0 : Nat) = 0)), ite_false'' ha]
          simp [PProjAtom.eval]
  | succ d ihd =>
      rw [show 2 * A.numVerts + 2 + (d + 1) = (2 * A.numVerts + 2 + d) + 1 by omega]
      exact hstep_single (2 * A.numVerts + 2 + d) ⟨0, hw_pos⟩ ⟨0, hw_pos⟩ _ fun a => by
        dsimp only [edgeW]; rw [abpToGridAtom_pad]
        by_cases ha : a = ⟨0, hw_pos⟩
        · subst ha; rw [ite_true'' rfl, ihd, ite_true'' ⟨rfl, rfl⟩, PProjAtom.eval, map_one, mul_one]
        · rw [ite_false'' (fun h => ha (Fin.ext h.1) : ¬ (a.1 = 0 ∧ (0 : Nat) = 0)), ite_false'' ha]
          simp [PProjAtom.eval]
private theorem gridDP_eq_matProd {S : Type} [CommRing S] (w : Nat) (hw : 0 < w)
    (eW : Nat → Fin w → Fin w → S) : ∀ k (b : Fin w), gridDP w eW k b =
      (List.ofFn fun p : Fin k => Matrix.of fun i j : Fin w => eW p.1 i j).prod ⟨0, hw⟩ b
  | 0, b => by
      simp only [gridDP, List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      by_cases hb : b.1 = 0 <;> simp [hb, (Fin.ext_iff : (⟨0, hw⟩ = b) ↔ 0 = b.1), eq_comm]
  | k + 1, b => by
      have hof : (List.ofFn fun p : Fin (k + 1) => Matrix.of fun i j : Fin w => eW p.1 i j) =
          (List.ofFn fun p : Fin k => Matrix.of fun i j : Fin w => eW p.1 i j) ++
          [Matrix.of fun i j : Fin w => eW k i j] :=
        List.ext_getElem (by simp) fun t ht _ => by
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs
          · rfl
          · have htk : t = k := by simp only [List.length_ofFn] at ht; omega
            subst htk; simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hof, List.prod_append, List.prod_singleton, Matrix.mul_apply, Fin.sum_univ_def]
      conv_lhs => unfold gridDP
      exact congrArg List.sum (List.map_congr_left fun a _ => by rw [gridDP_eq_matProd w hw eW k a]; rfl)
private theorem abp_pProj_to_immFamily {R : Type} [CommRing R] {P : PolyFamily R} (hP : InVBP R P) :
    IsPProjection R P (immFamily R) := by
  obtain ⟨_, A, cs, ks, hwf, hsz, hev⟩ := hP
  let m : Nat → Nat := fun n => max ((A n).numVerts + (A n).edges.length + 1) (2 * (A n).numVerts + 2)
  let σ : (n : Nat) → Fin ((immFamily R).numVars (m n)) → PProjAtom R (P.numVars n) := fun n idx =>
    let q := finProdFinEquiv.symm idx; let ij := finProdFinEquiv.symm q.2; abpToGridAtom (A n) q.1.1 ij.1.1 ij.2.1
  refine ⟨m, σ, ⟨3 * cs + 2, ks, fun n => ?_⟩, fun {S} _ ι n x => ?_⟩
  · have hs := hsz n; dsimp only [ABP.size] at hs
    have h1 : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    dsimp only [m]; rw [max_le_iff]; constructor <;> nlinarith
  · have hm_pos : 0 < m n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (le_max_right _ _)
    dsimp only [immFamily]; split_ifs with hm
    · exact absurd hm (Nat.ne_of_gt hm_pos)
    · have hcongr : (fun p : Fin (m n) => Matrix.of fun i j : Fin (m n) => (σ n (immVar p i j)).eval ι x) =
          fun p : Fin (m n) => Matrix.of fun i j : Fin (m n) => (abpToGridAtom (A n) p.1 i.1 j.1).eval ι x := by
        funext p; ext i j; dsimp only [σ, immVar]; simp [finProdFinEquiv.symm_apply_apply]
      rw [hcongr, (rfl : (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin (m n)) = ⟨0, hm_pos⟩),
        ← gridDP_eq_matProd (m n) hm_pos (fun t a b => (abpToGridAtom (A n) t a.1 b.1).eval ι x) (m n) ⟨0, hm_pos⟩,
        abpToGrid_eval (A n) (hwf n) (m n) (m n) (le_max_left _ _) (le_max_right _ _) ι x, hev ι n x]
private theorem gridDP_congr {S : Type} [CommRing S] (w : Nat) (e1 e2 : Nat → Fin w → Fin w → S) :
    ∀ k (_ : ∀ t < k, ∀ a b, e1 t a b = e2 t a b) (b : Fin w), gridDP w e1 k b = gridDP w e2 k b
  | 0, _, _ => rfl
  | k + 1, hk, b => by
      conv_lhs => unfold gridDP
      conv_rhs => unfold gridDP
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      rw [gridDP_congr w e1 e2 k (fun t ht => hk t (Nat.lt_succ_of_lt ht)) a, hk k (Nat.lt_succ_self k) a b]
private def immEdgeAtom (R : Type) [CommRing R] (n t a b : Nat) : PProjAtom R ((immFamily R).numVars n) :=
  if ht : t < n then if ha : a < n then
    if hb : b < n then .var (immVar ⟨t, ht⟩ ⟨a, ha⟩ ⟨b, hb⟩) else .const 0 else .const 0
  else if 0 < n ∧ a = 0 ∧ b = 0 then .const 1 else .const 0
private theorem gridDP_immEdgeAtom_eq {R S : Type} [CommRing R] [CommRing S] (ι : R →+* S) (n : Nat)
    (x : Fin ((immFamily R).numVars n) → S) :
    gridDP (n + 1) (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) (n + 1) ⟨0, Nat.succ_pos n⟩ =
      (immFamily R).evalHom ι n x := by
  by_cases hn : n = 0
  · subst hn; conv_lhs => simp only [gridDP]
    rw [show (List.finRange 1).map (fun a : Fin 1 =>
      (if a.1 = 0 then (1 : S) else 0) * (immEdgeAtom R 0 0 a.1 0).eval ι x) = [0] by
      simp [immEdgeAtom, PProjAtom.eval], List.sum_singleton]; simp [immFamily]
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn; let x' : Fin (n * (n * n)) → S := x
    have hdp : ∀ k (hk : k ≤ n) (b : Fin (n + 1)),
        gridDP (n + 1) (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) k b =
          if hb : b.1 < n then (List.ofFn fun p : Fin k => Matrix.of fun i j : Fin n =>
            x' (immVar ⟨p.1, by omega⟩ i j)).prod ⟨0, hn0⟩ ⟨b.1, hb⟩ else 0 := fun k => by
      induction k with
      | zero =>
          intro _ b; conv_lhs => simp only [gridDP]
          by_cases hb : b.1 < n
          · rw [dite_eq_left_of_eq_true (eq_true hb)]; simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
            by_cases hb0 : b.1 = 0 <;> simp [hb0, (Fin.ext_iff : (⟨0, hn0⟩ : Fin n) = ⟨b.1, hb⟩ ↔ 0 = b.1), eq_comm]
          · rw [dite_eq_right_of_eq_false (eq_false hb), ite_false'' (by omega)]
      | succ k ih =>
          intro hk b; have hklt : k < n := by omega
          conv_lhs => simp only [gridDP]
          by_cases hb : b.1 < n
          · rw [dite_eq_left_of_eq_true (eq_true hb), finRange_succ_last_map n, List.sum_append, List.sum_singleton]
            have hlast : gridDP (n + 1) (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) k ⟨n, Nat.lt_succ_self n⟩ *
                (immEdgeAtom R n k n b.1).eval ι x = 0 := by simp [immEdgeAtom, hklt, PProjAtom.eval]
            have hof : (List.ofFn fun p : Fin (k + 1) => Matrix.of fun i j : Fin n => x' (immVar ⟨p.1, by omega⟩ i j)) =
                (List.ofFn fun p : Fin k => Matrix.of fun i j : Fin n => x' (immVar ⟨p.1, by omega⟩ i j)) ++
                [Matrix.of fun i j : Fin n => x' (immVar ⟨k, hklt⟩ i j)] :=
              List.ext_getElem (by simp) fun t ht _ => by
                simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]; split_ifs
                · rfl
                · have htk : t = k := by simp only [List.length_ofFn] at ht; omega
                  subst htk; simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [hlast, add_zero, hof, List.prod_append, List.prod_singleton, Matrix.mul_apply, Fin.sum_univ_def]
            refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
            rw [ih (by omega) ⟨a.1, Nat.lt_succ_of_lt a.isLt⟩, dite_eq_left_of_eq_true (eq_true a.isLt)]
            simp [immEdgeAtom, hklt, a.isLt, hb, PProjAtom.eval, x']
          · rw [dite_eq_right_of_eq_false (eq_false hb)]; exact List.sum_eq_zero fun z hz => by
              rw [List.mem_map] at hz; obtain ⟨a, _, rfl⟩ := hz; simp [immEdgeAtom, hklt, hb, PProjAtom.eval]
    have hfin : gridDP (n + 1) (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) (n + 1) ⟨0, Nat.succ_pos n⟩ =
        gridDP (n + 1) (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) n ⟨0, Nat.succ_pos n⟩ := by
      conv_lhs => simp only [gridDP]
      rw [show ((List.finRange (n + 1)).map fun a : Fin (n + 1) => gridDP (n + 1) (fun t a b =>
            (immEdgeAtom R n t a.1 b.1).eval ι x) n a * (immEdgeAtom R n n a.1 0).eval ι x) =
          (List.finRange (n + 1)).map fun a : Fin (n + 1) => if a = ⟨0, Nat.succ_pos n⟩ then
            gridDP (n + 1) (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) n ⟨0, Nat.succ_pos n⟩ else 0 from
        List.map_congr_left fun a _ => by
          by_cases ha : a = ⟨0, Nat.succ_pos n⟩
          · subst ha; simp [immEdgeAtom, hn0, PProjAtom.eval]
          · rw [ite_false'' ha, (by rw [immEdgeAtom, dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl n)),
              ite_false'' (fun h => ha (Fin.ext h.2.1))]; simp [PProjAtom.eval] :
              (immEdgeAtom R n n a.1 0).eval ι x = 0), mul_zero],
        listSumIteSingle' (List.nodup_finRange (n + 1)) ⟨0, Nat.succ_pos n⟩ (List.mem_finRange _)]
    rw [hfin, hdp n (le_refl n) ⟨0, Nat.succ_pos n⟩, dite_eq_left_of_eq_true (eq_true hn0)]
    dsimp only [immFamily]; simp only [hn, ↓reduceDIte, x']
/-- **`IMM_{n, n}` Lies in `VBP` (`immFamily_inVBP`):**
Over every commutative ring `[CommRing R]`, `immFamily R` belongs to `InVBP R` via `gridDPToABP`. -/
theorem immFamily_inVBP (R : Type) [CommRing R] : InVBP R (immFamily R) := by
  let eAt (n t : Nat) (a b : Fin (n + 1)) : PProjAtom R ((immFamily R).numVars n) := immEdgeAtom R n t a.1 b.1
  refine ⟨⟨1, 3, fun n => by
      dsimp only [immFamily]; have : (n + 2) ^ 3 = n * (n * n) + 6 * n ^ 2 + 12 * n + 8 := by ring
      nlinarith⟩,
    fun n => gridDPToABP (n + 1) (n + 1) (eAt n) [], 1, 3,
    fun n => (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1) (Nat.succ_pos n) (eAt n) [] (RingHom.id R)
      (fun _ => 0)).1,
    fun n => (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1) (Nat.succ_pos n) (eAt n) [] (RingHom.id R)
      (fun _ => 0)).2.1.trans (by
      simp only [List.length_nil]; have : (n + 2) ^ 3 = n * (n * n) + 6 * n ^ 2 + 12 * n + 8 := by ring
      nlinarith),
    fun {S} _ ι n x => by
      have h := (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1) (Nat.succ_pos n) (eAt n) [] ι x).2.2
      simp only [List.map_nil, List.prod_nil, one_mul] at h; exact h.trans (gridDP_immEdgeAtom_eq ι n x)⟩
/-- **Completeness of Iterated Matrix Multiplication (`immFamily_isVBPComplete`):**
Over every `[CommRing R]`, `immFamily R` is `VBP`-complete (`InVBP R` ∧ `IsVBPHard R`). -/
theorem immFamily_isVBPComplete (R : Type) [CommRing R] : IsVBPComplete R (immFamily R) :=
  ⟨immFamily_inVBP R, fun _ hP => abp_pProj_to_immFamily hP⟩
private abbrev vbpDG (L : Nat) : DGraph :=
  ⟨L + 1, (List.finRange L).map fun t => (⟨t.1, by omega⟩, ⟨t.1 + 1, by omega⟩)⟩
private def vbpDAdjB (w L : Nat) (u v : Fin ((L + 1) * w)) : Bool :=
  decide (v.1 / w = u.1 / w + 1) && decide (0 < u.1 / w ∨ u.1 % w = 0) && decide (v.1 / w < L ∨ v.1 % w = 0)
private abbrev vbpDH (w L : Nat) : DGraph :=
  mkDGraphFromAdj (Equiv.refl (Fin ((L + 1) * w))) (List.finRange ((L + 1) * w)) (vbpDAdjB w L)
private theorem vbpDH_adj_iff (w L : Nat) (u v : Fin ((L + 1) * w)) :
    (vbpDH w L).adj u v = true ↔ vbpDAdjB w L u v = true :=
  mkDGraphFromAdj_adj_iff (Equiv.refl _) (List.finRange _) List.mem_finRange (vbpDAdjB w L) u v
private def vbpDVert {w L : Nat} (hw : 0 < w) (t : Nat) (a : Fin w) : Fin ((L + 1) * w) :=
  if ht : t ≤ L then ⟨t * w + a.1, by have := a.isLt; nlinarith⟩ else ⟨0, Nat.mul_pos (Nat.succ_pos L) hw⟩
private theorem vbpDVert_div_mod {w L : Nat} (hw : 0 < w) {t : Nat} (ht : t ≤ L) (a : Fin w) :
    (vbpDVert (L := L) hw t a).1 / w = t ∧ (vbpDVert (L := L) hw t a).1 % w = a.1 := by
  simp only [vbpDVert, ht, ↓reduceDIte]
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt a.isLt, Nat.add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]⟩
private def vbpDMap {w L : Nat} (hw : 0 < w) (f : Fin (L - 1) → Fin w) (t : Fin (L + 1)) : Fin ((L + 1) * w) :=
  vbpDVert hw t.1 (gridSlotPath hw L f t.1)
private theorem vbpDMap_hom_and_inj {w L : Nat} (hw : 0 < w) (f : Fin (L - 1) → Fin w) :
    isDGraphHomB (vbpDG L) (vbpDH w L) (vbpDMap hw f) = true ∧ Function.Injective (vbpDMap hw f) := by
  refine ⟨?_, fun t₁ t₂ h => Fin.ext ?_⟩
  · dsimp only [isDGraphHomB]; rw [List.all_eq_true]; intro ⟨u, v⟩ he
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at he
    obtain ⟨t, rfl, rfl⟩ := he; have ht := t.isLt
    change (vbpDH w L).adj (vbpDMap hw f _) (vbpDMap hw f _) = true; rw [vbpDH_adj_iff]
    have h1 := vbpDVert_div_mod (L := L) hw (t := t.1) (by omega) (gridSlotPath hw L f t.1)
    have h2 := vbpDVert_div_mod (L := L) hw (t := t.1 + 1) (by omega) (gridSlotPath hw L f (t.1 + 1))
    dsimp only [vbpDAdjB, vbpDMap]; rw [h1.1, h1.2, h2.1, h2.2]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨trivial, by
        by_cases ht0 : t.1 = 0 <;> [exact Or.inr (by simp [ht0, gridSlotPath]); exact Or.inl (by omega)]⟩,
      by by_cases htL : t.1 + 1 = L <;> [exact Or.inr (by simp [htL, gridSlotPath]); exact Or.inl (by omega)]⟩
  · have ht1 := t₁.isLt; have ht2 := t₂.isLt
    exact (vbpDVert_div_mod (L := L) hw (t := t₁.1) (by omega) (gridSlotPath hw L f t₁.1)).1.symm.trans
      ((congrArg (fun z : Fin ((L + 1) * w) => z.1 / w) h).trans
        (vbpDVert_div_mod (L := L) hw (t := t₂.1) (by omega) (gridSlotPath hw L f t₂.1)).1)
private theorem vbpD_rigidity {w L : Nat} (hw : 0 < w) (hL : 0 < L)
    (φ : Fin (L + 1) → Fin ((L + 1) * w)) (hhom : isDGraphHomB (vbpDG L) (vbpDH w L) φ = true) :
    (∃ f : Fin (L - 1) → Fin w, φ = vbpDMap hw f) ∧ Function.Injective φ := by
  dsimp only [isDGraphHomB] at hhom; rw [List.all_eq_true] at hhom
  have hadj : ∀ t : Fin L, vbpDAdjB w L (φ ⟨t.1, by have := t.isLt; omega⟩)
      (φ ⟨t.1 + 1, by have := t.isLt; omega⟩) = true :=
    fun t => (vbpDH_adj_iff w L _ _).mp (hhom _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩))
  have hstep : ∀ t : Fin L, (φ ⟨t.1 + 1, by have := t.isLt; omega⟩).1 / w =
      (φ ⟨t.1, by have := t.isLt; omega⟩).1 / w + 1 :=
    fun t => by have h := hadj t; simp only [vbpDAdjB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
  have hadd : ∀ k (hk : k ≤ L), (φ ⟨k, by omega⟩).1 / w = (φ ⟨0, Nat.succ_pos L⟩).1 / w + k := fun k => by
    induction k with | zero => intro _; rfl | succ k ih => intro hk; rw [hstep ⟨k, by omega⟩, ih (by omega)]; omega
  have hLlt : (φ ⟨L, Nat.lt_succ_self L⟩).1 / w < L + 1 :=
    Nat.div_lt_of_lt_mul (by have := (φ ⟨L, Nat.lt_succ_self L⟩).isLt; nlinarith)
  have h0_eq : (φ ⟨0, Nat.succ_pos L⟩).1 / w = 0 := by
    have hL_add := hadd L (le_refl L); change (φ ⟨L, Nat.lt_succ_self L⟩).1 / w = _ + L at hL_add
    have hle : (φ ⟨0, Nat.succ_pos L⟩).1 / w + L ≤ 0 + L := by rw [← hL_add, zero_add]; exact Nat.lt_succ_iff.mp hLlt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right hle)
  have hdiv : ∀ t : Fin (L + 1), (φ t).1 / w = t.1 := fun t => by
    have h := hadd t.1 (Nat.lt_succ_iff.mp t.isLt)
    rw [show (⟨t.1, _⟩ : Fin (L + 1)) = t from Fin.ext rfl, h0_eq, Nat.zero_add] at h; exact h
  have hs0 : (φ ⟨0, Nat.succ_pos L⟩).1 % w = 0 := by
    have h := hadj ⟨0, hL⟩; simp only [vbpDAdjB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [hdiv ⟨0, Nat.succ_pos L⟩] at h; rcases h.1.2 with h' | h'; exact absurd h' (Nat.lt_irrefl 0); exact h'
  have hsL : (φ ⟨L, Nat.lt_succ_self L⟩).1 % w = 0 := by
    have h := hadj ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    simp only [vbpDAdjB, Bool.and_eq_true, decide_eq_true_eq, show L - 1 + 1 = L by omega] at h
    rw [hdiv ⟨L, Nat.lt_succ_self L⟩] at h; rcases h.2 with h' | h'; exact absurd h' (Nat.lt_irrefl L); exact h'
  let f : Fin (L - 1) → Fin w := fun i => ⟨(φ ⟨i.1 + 1, by have := i.isLt; omega⟩).1 % w, Nat.mod_lt _ hw⟩
  refine ⟨⟨f, funext fun t => Fin.ext (by
    have hdt : t.1 ≤ L := by have := t.isLt; omega
    have hmod_slot : (φ t).1 % w = (gridSlotPath hw L f t.1).1 := by
      dsimp only [gridSlotPath]; split_ifs with ht0 htl
      · rw [show t = ⟨0, Nat.succ_pos L⟩ from Fin.ext ht0, hs0]
      · exact congrArg (fun k : Fin (L + 1) => (φ k).1 % w) (Fin.ext (by dsimp; omega))
      · rw [show t = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext (le_antisymm hdt (Nat.not_lt.mp htl)), hsL]
    dsimp only [vbpDMap, vbpDVert]; rw [dite_eq_left_of_eq_true (eq_true hdt)]
    calc (φ t).1 = w * ((φ t).1 / w) + (φ t).1 % w := (Nat.div_add_mod (φ t).1 w).symm
      _ = t.1 * w + (gridSlotPath hw L f t.1).1 := by rw [hdiv t, hmod_slot, Nat.mul_comm])⟩,
    fun t₁ t₂ heq => Fin.ext (by rw [← hdiv t₁, ← hdiv t₂, heq])⟩
private theorem vbpD_eval_eq_gridDP {S : Type} [CommRing S] {w L : Nat} (hw : 0 < w) (hL : 0 < L)
    (y : Fin ((vbpDH w L).numV * (vbpDH w L).numV) → S) : dirHomPoly S (vbpDG L) (vbpDH w L) y =
      gridDP w (fun t a b => if _ : t < L then
        y (dEdgeVar (vbpDH w L).numV (vbpDVert hw t a) (vbpDVert hw (t + 1) b)) else 0) L ⟨0, hw⟩ := by
  let vmap : (Fin (L - 1) → Fin w) → (Fin (vbpDG L).numV → Fin (vbpDH w L).numV) := vbpDMap hw
  have hmap_inj : Function.Injective vmap := fun f₁ f₂ heq => funext fun i => by
    have hi := i.isLt; have hv := congrArg Fin.val (congrFun heq ⟨i.1 + 1, by dsimp [vbpDG]; omega⟩)
    simp only [vmap, vbpDMap, vbpDVert, (by omega : i.1 + 1 ≤ L), ↓reduceDIte] at hv
    exact Fin.ext (by simpa [gridSlotPath, (by omega : i.1 + 1 < L)] using
      (divModPairEq' (gridSlotPath hw L f₁ (i.1 + 1)).isLt (gridSlotPath hw L f₂ (i.1 + 1)).isLt hv).2)
  have hperm : (dirHomList (vbpDG L) (vbpDH w L)).Perm ((allFinFns (L - 1) w).map vmap) := by
    refine (List.perm_ext_iff_of_nodup (mem_dirHomList_iff _ _ fun _ => ⟨0, Nat.mul_pos (Nat.succ_pos L) hw⟩).2
      ((allFinFns_mem_and_nodup (L - 1) w).2.map hmap_inj)).mpr fun φ => ?_
    rw [(mem_dirHomList_iff _ _ φ).1, List.mem_map]
    exact ⟨fun h => let ⟨⟨f, hf⟩, _⟩ := vbpD_rigidity hw hL φ h; ⟨f, (allFinFns_mem_and_nodup _ _).1 f, hf.symm⟩,
      fun ⟨f, _, hf⟩ => hf ▸ (vbpDMap_hom_and_inj hw f).1⟩
  unfold dirHomPoly
  rw [list_sum_perm_eq hperm (fun φ => dHomMonomial (vbpDG L) φ y), List.map_map, gridDP_eq_sum_allFinFns hw hL]
  refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
  dsimp only [Function.comp_def, dHomMonomial, vmap, vbpDG]; rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun t _ => by simp [vbpDMap, t.isLt])
/-- **`CLV18` Theorem 29 Pattern Family (`DH`, Directed `VBP` Homomorphism Polynomials):**
Directed layered-grid homomorphism polynomial family `f_{P_{n+1}, H_{n+1,n+1}, DH}` over `R`. -/
def clv18VBPDHFamily (R : Type) [CommRing R] : PolyFamily R :=
  dirHomPolyFamily R (fun n => vbpDG (n + 1)) (fun n => vbpDH (n + 1) (n + 1))
/-- **`CLV18` Theorem 29 Pattern Family (`IDH`, Injective Directed `VBP` Homomorphism Polynomials):**
Injective directed layered-grid homomorphism family `f_{P_{n+1}, H_{n+1,n+1}, IDH}` over `R`. -/
def clv18VBPIDHFamily (R : Type) [CommRing R] : PolyFamily R :=
  injDirHomPolyFamily R (fun n => vbpDG (n + 1)) (fun n => vbpDH (n + 1) (n + 1))
/-- **`CLV18` Theorem 29 (`VBP`-Completeness & `DH = IDH` of Directed Homomorphisms):**
Over `[CommRing R]`, `clv18VBPDHFamily R = clv18VBPIDHFamily R`, both `≡_p` `immFamily R`, and `IsVBPComplete R`. -/
theorem clv18_theorem29_vbp_complete_dh_idh (R : Type) [CommRing R] :
    clv18VBPDHFamily R = clv18VBPIDHFamily R ∧ IsPPolyEquiv R (clv18VBPDHFamily R) (immFamily R) ∧
    IsVBPComplete R (clv18VBPDHFamily R) ∧ IsVBPComplete R (clv18VBPIDHFamily R) := by
  have heq : clv18VBPDHFamily R = clv18VBPIDHFamily R := by
    dsimp only [clv18VBPDHFamily, clv18VBPIDHFamily, dirHomPolyFamily, injDirHomPolyFamily]; congr 1
    funext S _ ι n y
    exact dirHomPoly_eq_injDirHomPoly S _ _ (fun φ h => (vbpD_rigidity (Nat.succ_pos n) (Nat.succ_pos n) φ h).2) y
  have hin : InVBP R (clv18VBPDHFamily R) := by
    let eAt (n t : Nat) (a b : Fin (n + 1)) :
        PProjAtom R ((vbpDH (n + 1) (n + 1)).numV * (vbpDH (n + 1) (n + 1)).numV) :=
      if _ : t < n + 1 then .var (dEdgeVar (vbpDH (n + 1) (n + 1)).numV
        (vbpDVert (Nat.succ_pos n) t a) (vbpDVert (Nat.succ_pos n) (t + 1) b)) else .const 0
    refine ⟨⟨4, 4, fun n => by change ((n + 2) * (n + 1)) * ((n + 2) * (n + 1)) ≤ _; nlinarith [sq (n + 2)]⟩,
      fun n => gridDPToABP (n + 1) (n + 1) (eAt n) [], 4, 3,
      fun n => (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1)
        (Nat.succ_pos n) (eAt n) [] (RingHom.id R) (fun _ => 0)).1,
      fun n => le_trans (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1)
        (Nat.succ_pos n) (eAt n) [] (RingHom.id R) (fun _ => 0)).2.1
        (by simp only [List.length_nil]; nlinarith [sq (n + 2)]),
      fun {S} _ ι n y => by
        let y' : Fin ((vbpDH (n + 1) (n + 1)).numV * (vbpDH (n + 1) (n + 1)).numV) → S := y
        have h := (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1) (Nat.succ_pos n) (eAt n) [] ι y').2.2
        simp only [List.map_nil, List.prod_nil, one_mul] at h
        change (gridDPToABP (n + 1) (n + 1) (eAt n) []).evalRing ι y' =
          dirHomPoly S (vbpDG (n + 1)) (vbpDH (n + 1) (n + 1)) y'
        rw [h, vbpD_eval_eq_gridDP (Nat.succ_pos n) (Nat.succ_pos n) y']
        exact gridDP_congr (n + 1) _ _ (n + 1) (fun t ht a b => by simp only [eAt, ht, ↓reduceDIte, PProjAtom.eval]) _⟩
  have himm : IsPProjection R (immFamily R) (clv18VBPDHFamily R) := by
    let σ : (n : Nat) → Fin ((vbpDH (n + 1) (n + 1)).numV * (vbpDH (n + 1) (n + 1)).numV) →
        PProjAtom R ((immFamily R).numVars n) := fun n idx =>
      let w := n + 1; let N := (w + 1) * w; let u0 := idx.1 / N; let v0 := idx.1 % N
      if v0 / w = u0 / w + 1 then immEdgeAtom R n (u0 / w) (u0 % w) (v0 % w) else .const 0
    refine ⟨id, σ, ⟨1, 1, fun _ => by simp⟩, fun {S} _ ι n x => ?_⟩
    change dirHomPoly S (vbpDG (n + 1)) (vbpDH (n + 1) (n + 1)) (fun j => (σ n j).eval ι x) = _
    rw [vbpD_eval_eq_gridDP (Nat.succ_pos n) (Nat.succ_pos n) (fun j => (σ n j).eval ι x)]
    refine (gridDP_congr (n + 1) _ (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) (n + 1) (fun t ht a b => ?_)
      ⟨0, Nat.succ_pos n⟩).trans (gridDP_immEdgeAtom_eq ι n x)
    simp only [ht, ↓reduceDIte]; obtain ⟨hd, hm⟩ := dEdgeVar_div_mod (vbpDVert (L := n + 1) (Nat.succ_pos n) t a)
      (vbpDVert (L := n + 1) (Nat.succ_pos n) (t + 1) b)
    have hu := vbpDVert_div_mod (L := n + 1) (Nat.succ_pos n) (t := t) (by omega) a
    have hv := vbpDVert_div_mod (L := n + 1) (Nat.succ_pos n) (t := t + 1) (by omega) b
    dsimp only [σ, vbpDH, mkDGraphFromAdj, mkDGraph]; rw [hd, hm, hu.1, hu.2, hv.1, hv.2]; simp
  have hcomp : IsVBPComplete R (clv18VBPDHFamily R) :=
    ⟨hin, fun P hP => ((immFamily_isVBPComplete R).2 P hP).trans himm⟩
  exact ⟨heq, ⟨(immFamily_isVBPComplete R).2 _ hin, himm⟩, hcomp, heq ▸ hcomp⟩
/-! ### Part 4C: Theorem 28 — `VBP`-Completeness of Undirected `IH` (`[CLV18-E3]`) -/
private abbrev vbpUNumV (w L k₁ k₂ : Nat) : Nat := (L + 1) * w + k₁ + k₂
private def vbpUCycVert (anc len off p : Nat) : Nat :=
  if p = 1 then anc else if p = 0 then off else if p ≤ len then off + (p - 1) else off
private def vbpUSpikePos (off len v : Nat) : Option Nat :=
  if off ≤ v ∧ v < off + len then some (if v = off then 0 else v - off + 1) else none
private def vbpUSpikeTag (anc len off v : Nat) : Option Nat :=
  if v = anc then some 1 else vbpUSpikePos off len v
private theorem vbpUCycVert_lt {anc len off p : Nat} (ha : anc < off + len) (_hl : 3 ≤ len) (hp : p ≤ len) :
    vbpUCycVert anc len off p < off + len := by unfold vbpUCycVert; split_ifs <;> omega
private theorem vbpUCycVert_inj {anc len off p₁ p₂ : Nat} (ha : anc < off) (_hl : 3 ≤ len)
    (h1 : p₁ ≤ len) (h2 : p₂ ≤ len) (heq : vbpUCycVert anc len off p₁ = vbpUCycVert anc len off p₂) : p₁ = p₂ := by
  unfold vbpUCycVert at heq; split_ifs at heq <;> omega
private theorem vbpUSpikePos_some {anc len off v p : Nat} (_ha : anc < off) (hl : 3 ≤ len) :
    vbpUSpikePos off len v = some p ↔ p ≠ 1 ∧ p ≤ len ∧ v = vbpUCycVert anc len off p := by
  unfold vbpUSpikePos vbpUCycVert; constructor
  · intro h; by_cases h1 : off ≤ v ∧ v < off + len
    · rw [ite_true'' h1, Option.some.injEq] at h; by_cases h2 : v = off
      · rw [ite_true'' h2] at h; cases h; exact ⟨by omega, by omega, by simp [h2]⟩
      · rw [ite_false'' h2] at h; cases h
        refine ⟨by omega, by omega, ?_⟩
        rw [ite_false'' (by omega : ¬ v - off + 1 = 1), ite_false'' (by omega : ¬ v - off + 1 = 0),
          ite_true'' (by omega : v - off + 1 ≤ len)]; omega
    · rw [ite_false'' h1] at h; cases h
  · rintro ⟨hp1, hpl, rfl⟩; by_cases hp0 : p = 0
    · subst hp0; simp [show 0 < len by omega]
    · rw [ite_false'' hp1, ite_false'' hp0, ite_true'' hpl,
        ite_true'' (by omega : off ≤ off + (p - 1) ∧ off + (p - 1) < off + len),
        ite_false'' (by omega : ¬ off + (p - 1) = off), Option.some.injEq, Nat.add_sub_cancel_left]; omega
private theorem vbpUSpikeTag_some {anc len off v p : Nat} (ha : anc < off) (hl : 3 ≤ len) :
    vbpUSpikeTag anc len off v = some p ↔ p ≤ len ∧ v = vbpUCycVert anc len off p := by
  unfold vbpUSpikeTag; constructor
  · intro h; split_ifs at h with hv
    · cases h; exact ⟨by omega, by simp [vbpUCycVert, hv]⟩
    · obtain ⟨_, hpl, rfl⟩ := (vbpUSpikePos_some ha hl).mp h; exact ⟨hpl, rfl⟩
  · rintro ⟨hpl, rfl⟩; by_cases hp1 : p = 1
    · subst hp1; simp [vbpUCycVert]
    · rw [ite_false'' (by unfold vbpUCycVert; split_ifs <;> omega : vbpUCycVert anc len off p ≠ anc)]
      exact (vbpUSpikePos_some ha hl).mpr ⟨hp1, hpl, rfl⟩
private def vbpUSpikeAdjDir (anc len off a b : Nat) : Bool :=
  match vbpUSpikeTag anc len off a, vbpUSpikeTag anc len off b with
  | some x, some y => (decide (x = 0) && decide (y = len)) || (decide (x < len) && decide (y = (x + 1) % len))
  | _, _ => false
private theorem vbpUSpikeAdjDir_iff {anc len off a b : Nat} (ha : anc < off) (hl : 3 ≤ len) :
    vbpUSpikeAdjDir anc len off a b = true ↔ ∃ x y : Nat, x ≤ len ∧ y ≤ len ∧
      a = vbpUCycVert anc len off x ∧ b = vbpUCycVert anc len off y ∧
      ((x = 0 ∧ y = len) ∨ (x < len ∧ y = (x + 1) % len)) := by
  unfold vbpUSpikeAdjDir; cases hta : vbpUSpikeTag anc len off a with
  | none =>
      simp only [Bool.false_eq_true, false_iff]; rintro ⟨x, _, hx, _, rfl, _, _⟩
      have := (vbpUSpikeTag_some ha hl).mpr ⟨hx, rfl⟩; rw [this] at hta; cases hta
  | some x =>
      cases htb : vbpUSpikeTag anc len off b with
      | none =>
          simp only [Bool.false_eq_true, false_iff]; rintro ⟨_, y, _, hy, _, rfl, _⟩
          have := (vbpUSpikeTag_some ha hl).mpr ⟨hy, rfl⟩; rw [this] at htb; cases htb
      | some y =>
          obtain ⟨hx, rfl⟩ := (vbpUSpikeTag_some ha hl).mp hta
          obtain ⟨hy, rfl⟩ := (vbpUSpikeTag_some ha hl).mp htb
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun h => ⟨x, y, hx, hy, rfl, rfl, h⟩, fun ⟨_, _, hx', hy', hxa, hyb, h⟩ => by
            rw [vbpUCycVert_inj ha hl hx hx' hxa, vbpUCycVert_inj ha hl hy hy' hyb]; exact h⟩
private theorem vbpUSpikeAdjDir_not_both_lt {anc len off C a b : Nat} (ha : anc < off) (_hCo : C ≤ off)
    (hl : 3 ≤ len) (h1 : a < C) (h2 : b < C) : vbpUSpikeAdjDir anc len off a b = false := by
  by_contra ht
  obtain ⟨x, y, _, _, hxa, hyb, hxy⟩ := (vbpUSpikeAdjDir_iff ha hl).mp (Bool.eq_true_of_not_eq_false ht)
  have hx1 : x = 1 := by by_contra hn1; rw [hxa] at h1; unfold vbpUCycVert at h1; split_ifs at h1 <;> omega
  have hy1 : y = 1 := by by_contra hn1; rw [hyb] at h2; unfold vbpUCycVert at h2; split_ifs at h2 <;> omega
  subst hx1; subst hy1; rcases hxy with ⟨h0, _⟩ | ⟨_, hm⟩; omega
  rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
private def vbpUScaffPairs (w L k₁ k₂ : Nat) :
    List (Fin (vbpUNumV w L k₁ k₂) × Fin (vbpUNumV w L k₁ k₂)) :=
  let C := (L + 1) * w; let N := vbpUNumV w L k₁ k₂
  let mkSpike := fun anc len off (ho : anc < off) (hl : 3 ≤ len) (hn : off + len ≤ N) =>
    let mkV := fun p (hp : p ≤ len) =>
      (⟨vbpUCycVert anc len off p, Nat.lt_of_lt_of_le (vbpUCycVert_lt (by omega) hl hp) hn⟩ : Fin N)
    (mkV 0 (by omega), mkV len (le_refl len)) ::
      (List.finRange len).map fun p => (mkV p.1 (by omega), mkV ((p.1 + 1) % len) (Nat.mod_lt _ (by omega)).le)
  if h : 0 < w ∧ 0 < L ∧ 3 ≤ k₁ ∧ 3 ≤ k₂ then
    mkSpike 0 k₁ C (Nat.mul_pos (Nat.succ_pos L) h.1) h.2.2.1 (by dsimp [N, vbpUNumV]; omega) ++
    mkSpike (L * w) k₂ (C + k₁) (by dsimp [C]; nlinarith [h.1]) h.2.2.2 (by dsimp [N, vbpUNumV]; omega)
  else []
private def vbpUGEdges (L k₁ k₂ : Nat) : List (Fin (vbpUNumV 1 L k₁ k₂) × Fin (vbpUNumV 1 L k₁ k₂)) :=
  (if _ : 0 < L then (List.finRange L).map fun t =>
    (⟨t.1, by dsimp [vbpUNumV]; omega⟩, ⟨t.1 + 1, by dsimp [vbpUNumV]; omega⟩) else []) ++
  vbpUScaffPairs 1 L k₁ k₂
private abbrev vbpUG (L k₁ k₂ : Nat) : UGraph := ⟨vbpUNumV 1 L k₁ k₂, vbpUGEdges L k₁ k₂⟩
private def vbpUAdjB (w L k₁ k₂ : Nat) (u v : Fin (vbpUNumV w L k₁ k₂)) : Bool :=
  let C := (L + 1) * w
  (decide (u.1 < C) && decide (v.1 < C) && decide (v.1 / w = u.1 / w + 1) &&
    decide (0 < u.1 / w ∨ u.1 % w = 0) && decide (v.1 / w < L ∨ v.1 % w = 0)) ||
  (decide (0 < w ∧ 0 < L ∧ 3 ≤ k₁ ∧ 3 ≤ k₂) &&
    (vbpUSpikeAdjDir 0 k₁ C u.1 v.1 || vbpUSpikeAdjDir (L * w) k₂ (C + k₁) u.1 v.1))
private def vbpUHEdges (w L k₁ k₂ : Nat) : List (Fin (vbpUNumV w L k₁ k₂) × Fin (vbpUNumV w L k₁ k₂)) :=
  (mkUGraphFromAdj (Equiv.refl (Fin (vbpUNumV w L k₁ k₂)))
    (List.finRange (vbpUNumV w L k₁ k₂)) (vbpUAdjB w L k₁ k₂)).edges
private abbrev vbpUH (w L k₁ k₂ : Nat) : UGraph := ⟨vbpUNumV w L k₁ k₂, vbpUHEdges w L k₁ k₂⟩
private theorem vbpUH_adj_iff (w L k₁ k₂ : Nat) (u v : Fin (vbpUNumV w L k₁ k₂)) :
    (vbpUH w L k₁ k₂).adj u v = true ↔ vbpUAdjB w L k₁ k₂ u v = true ∨ vbpUAdjB w L k₁ k₂ v u = true :=
  mkUGraphFromAdj_adj_iff (Equiv.refl _) (List.finRange _) List.mem_finRange (vbpUAdjB w L k₁ k₂) u v
private theorem vbpUAdjB_true_iff {w L k₁ k₂ : Nat} (hw : 0 < w) (hL : 0 < L) (hk1 : 3 ≤ k₁) (hk2 : 3 ≤ k₂)
    (u v : Fin (vbpUNumV w L k₁ k₂)) : vbpUAdjB w L k₁ k₂ u v = true ↔
      (u.1 < (L + 1) * w ∧ v.1 < (L + 1) * w ∧ v.1 / w = u.1 / w + 1 ∧
        (0 < u.1 / w ∨ u.1 % w = 0) ∧ (v.1 / w < L ∨ v.1 % w = 0)) ∨
      vbpUSpikeAdjDir 0 k₁ ((L + 1) * w) u.1 v.1 = true ∨
      vbpUSpikeAdjDir (L * w) k₂ ((L + 1) * w + k₁) u.1 v.1 = true := by
  simp only [vbpUAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hw, hL, hk1, hk2, and_self, true_and, and_assoc]
private theorem vbpUSpec_nonCore_aux {w L k₁ k₂ anc len off anc' len' off' : Nat}
    (hl : 3 ≤ len) (hl' : 3 ≤ len') (ho : anc < off) (ho' : anc' < off')
    (hdisj : ∀ a b, (b = anc' ∨ (off' ≤ b ∧ b < off' + len')) → off ≤ a → a < off + len → a ≠ b)
    (hmatch : ∀ (u v : Fin (vbpUNumV w L k₁ k₂)), vbpUAdjB w L k₁ k₂ u v = true ↔
      (u.1 < (L + 1) * w ∧ v.1 < (L + 1) * w ∧ v.1 / w = u.1 / w + 1 ∧
        (0 < u.1 / w ∨ u.1 % w = 0) ∧ (v.1 / w < L ∨ v.1 % w = 0)) ∨
      vbpUSpikeAdjDir anc len off u.1 v.1 = true ∨ vbpUSpikeAdjDir anc' len' off' u.1 v.1 = true)
    {x : Fin (vbpUNumV w L k₁ k₂)} (hxC : ¬ x.1 < (L + 1) * w) (hxr : off ≤ x.1 ∧ x.1 < off + len)
    {p : Nat} (_hp1 : p ≠ 1) (hpL : p ≤ len) (hxv : x.1 = vbpUCycVert anc len off p) :
    (p = len → ∀ wv : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj x wv = true →
      wv.1 = vbpUCycVert anc len off 0) ∧
    (p = 0 → ∀ wv : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj x wv = true →
      wv.1 = anc ∨ wv.1 = vbpUCycVert anc len off (len - 1) ∨ wv.1 = vbpUCycVert anc len off len) ∧
    (2 ≤ p → p < len → ∀ wv : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj x wv = true →
      wv.1 = (if p = 2 then anc else vbpUCycVert anc len off (p - 1)) ∨
      wv.1 = (if p + 1 = len then vbpUCycVert anc len off 0 else vbpUCycVert anc len off (p + 1))) := by
  have hne : ∀ (a : Nat) (b : Bool),
      (if b then vbpUSpikeAdjDir anc' len' off' x.1 a else vbpUSpikeAdjDir anc' len' off' a x.1) = false :=
    fun a b => by
    by_contra h; have ht := Bool.eq_true_of_not_eq_false h
    obtain ⟨v', hv', hxv'⟩ : ∃ v', v' ≤ len' ∧ x.1 = vbpUCycVert anc' len' off' v' := by
      cases b
      · obtain ⟨_, v', _, hv', _, hxb, _⟩ := (vbpUSpikeAdjDir_iff ho' hl').mp ht; exact ⟨v', hv', hxb⟩
      · obtain ⟨u', _, hu', _, hxa, _, _⟩ := (vbpUSpikeAdjDir_iff ho' hl').mp ht; exact ⟨u', hu', hxa⟩
    have := vbpUCycVert_lt (anc := anc') (len := len') (off := off') (by omega) hl' hv'
    exact hdisj x.1 x.1
      (by rw [hxv']; unfold vbpUCycVert; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (by omega))
      hxr.1 hxr.2 rfl
  have hdir : ∀ wv : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj x wv = true →
      (∃ x' y', x' ≤ len ∧ y' ≤ len ∧ x.1 = vbpUCycVert anc len off x' ∧ wv.1 = vbpUCycVert anc len off y' ∧
        ((x' = 0 ∧ y' = len) ∨ (x' < len ∧ y' = (x' + 1) % len))) ∨
      (∃ x' y', x' ≤ len ∧ y' ≤ len ∧ wv.1 = vbpUCycVert anc len off x' ∧ x.1 = vbpUCycVert anc len off y' ∧
        ((x' = 0 ∧ y' = len) ∨ (x' < len ∧ y' = (x' + 1) % len))) := fun wv hwv => by
    rw [vbpUH_adj_iff, hmatch x wv, hmatch wv x] at hwv
    rcases hwv with (⟨h1, _⟩ | h | h) | (⟨_, h2, _⟩ | h | h)
    · exact absurd h1 hxC
    · exact Or.inl ((vbpUSpikeAdjDir_iff ho hl).mp h)
    · rw [show vbpUSpikeAdjDir anc' len' off' x.1 wv.1 = false from hne wv.1 true] at h; cases h
    · exact absurd h2 hxC
    · exact Or.inr ((vbpUSpikeAdjDir_iff ho hl).mp h)
    · rw [show vbpUSpikeAdjDir anc' len' off' wv.1 x.1 = false from hne wv.1 false] at h; cases h
  refine ⟨fun hpl wv hwv => ?_, fun hpz wv hwv => ?_, fun hp2 hplt wv hwv => ?_⟩
  · rcases hdir wv hwv with ⟨x', _, hx', _, hxa, _, hc⟩ | ⟨x', _, _, hy', hxa, hyb, hc⟩
    · rw [vbpUCycVert_inj ho hl hx' hpL (hxa.symm.trans hxv)] at hc; rcases hc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rw [vbpUCycVert_inj ho hl hy' hpL (hyb.symm.trans hxv)] at hc
      rcases hc with ⟨rfl, _⟩ | ⟨_, hm⟩; exact hxa; have := Nat.mod_lt (x' + 1) (by omega : 0 < len); omega
  · rcases hdir wv hwv with ⟨x', _, hx', _, hxa, hyb, hc⟩ | ⟨x', _, _, hy', hxa, hyb, hc⟩
    · rw [vbpUCycVert_inj ho hl hx' hpL (hxa.symm.trans hxv)] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, hm⟩; exact Or.inr (Or.inr hyb)
      left; rw [hpz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hm; rw [hyb, hm]; simp [vbpUCycVert]
    · rw [vbpUCycVert_inj ho hl hy' hpL (hyb.symm.trans hxv)] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, hm⟩; omega
      right; left; rw [hpz] at hm
      rw [hxa, show x' = len - 1 from by by_contra hne'; rw [Nat.mod_eq_of_lt (by omega : x' + 1 < len)] at hm; omega]
  · rcases hdir wv hwv with ⟨x', _, hx', _, hxa, hyb, hc⟩ | ⟨x', _, _, hy', hxa, hyb, hc⟩
    · rw [vbpUCycVert_inj ho hl hx' hpL (hxa.symm.trans hxv)] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, hm⟩; omega
      right; rw [hyb, hm]; split_ifs with hpn; rw [hpn, Nat.mod_self]; rw [Nat.mod_eq_of_lt (by omega)]
    · rw [vbpUCycVert_inj ho hl hy' hpL (hyb.symm.trans hxv)] at hc
      rcases hc with ⟨_, _⟩ | ⟨_, hm⟩; omega
      have hxm : x' = p - 1 := by
        by_cases hx1 : x' + 1 = len <;> [rw [hx1, Nat.mod_self] at hm; rw [Nat.mod_eq_of_lt (by omega)] at hm] <;> omega
      left; rw [hxa, hxm]; split_ifs with h2; subst h2; simp [vbpUCycVert]; rfl
private theorem vbpUSpec_cycAdj_aux {w L k₁ k₂ anc len off anc' len' off' : Nat}
    (hl : 3 ≤ len) (hl' : 3 ≤ len') (ho : anc < off) (ho' : anc' < off') (hCo : (L + 1) * w ≤ off)
    (hdisj : ∀ a b, (a = anc ∨ (off ≤ a ∧ a < off + len)) → (b = anc' ∨ (off' ≤ b ∧ b < off' + len')) → a ≠ b)
    (hmatch : ∀ (u v : Fin (vbpUNumV w L k₁ k₂)), vbpUAdjB w L k₁ k₂ u v = true ↔
      (u.1 < (L + 1) * w ∧ v.1 < (L + 1) * w ∧ v.1 / w = u.1 / w + 1 ∧
        (0 < u.1 / w ∨ u.1 % w = 0) ∧ (v.1 / w < L ∨ v.1 % w = 0)) ∨
      vbpUSpikeAdjDir anc len off u.1 v.1 = true ∨ vbpUSpikeAdjDir anc' len' off' u.1 v.1 = true)
    (u₁ u₂ : Fin (vbpUNumV w L k₁ k₂)) {p₁ p₂ : Nat} (hp1 : p₁ < len) (hp2 : p₂ < len)
    (hu1 : u₁.1 = vbpUCycVert anc len off p₁) (hu2 : u₂.1 = vbpUCycVert anc len off p₂) :
    (vbpUH w L k₁ k₂).adj u₁ u₂ = true ↔ (p₁ + 1) % len = p₂ ∨ (p₂ + 1) % len = p₁ := by
  have hnc : ∀ q₁ q₂, q₁ < len → q₂ < len →
      ¬ (vbpUCycVert anc len off q₁ < (L + 1) * w ∧ vbpUCycVert anc len off q₂ < (L + 1) * w ∧
        vbpUCycVert anc len off q₂ / w = vbpUCycVert anc len off q₁ / w + 1) := fun q₁ q₂ _ _ ⟨ha, hb, hd⟩ => by
    have hq1 : q₁ = 1 := by unfold vbpUCycVert at ha; split_ifs at ha <;> omega
    have hq2 : q₂ = 1 := by unfold vbpUCycVert at hb; split_ifs at hb <;> omega
    subst hq1; subst hq2; omega
  have hmem : ∀ q, q < len → vbpUCycVert anc len off q = anc ∨
      (off ≤ vbpUCycVert anc len off q ∧ vbpUCycVert anc len off q < off + len) :=
    fun q _ => by unfold vbpUCycVert; split_ifs <;> first | exact Or.inl rfl | exact Or.inr (by omega)
  have hnoOth : ∀ {a b : Nat}, (a = anc ∨ (off ≤ a ∧ a < off + len)) → (b = anc ∨ (off ≤ b ∧ b < off + len)) →
      vbpUSpikeAdjDir anc' len' off' a b = false := fun {a _} ha _ => by
    by_contra hf
    obtain ⟨_, _, _, _, hxa, _, _⟩ := (vbpUSpikeAdjDir_iff ho' hl').mp (Bool.eq_true_of_not_eq_false hf)
    exact hdisj _ _ ha (by rw [hxa]; unfold vbpUCycVert; split_ifs <;>
      first | exact Or.inl rfl | exact Or.inr (by omega)) rfl
  have hiff : ∀ {a b : Fin (vbpUNumV w L k₁ k₂)} {qa qb}, qa < len → qb < len →
      a.1 = vbpUCycVert anc len off qa → b.1 = vbpUCycVert anc len off qb →
      (vbpUSpikeAdjDir anc len off a.1 b.1 = true ↔ (qa + 1) % len = qb) := fun hqa hqb ha hb => by
    rw [vbpUSpikeAdjDir_iff ho hl]; refine ⟨fun ⟨_, _, _, _, hxa, hyb, hc⟩ => ?_,
      fun hm => ⟨_, _, hqa.le, hqb.le, ha, hb, Or.inr ⟨hqa, hm.symm⟩⟩⟩
    rw [← vbpUCycVert_inj ho hl hqa.le (by omega) (ha.symm.trans hxa),
      ← vbpUCycVert_inj ho hl hqb.le (by omega) (hb.symm.trans hyb)] at hc
    rcases hc with ⟨_, rfl⟩ | ⟨_, hm⟩; exact absurd hqb (Nat.lt_irrefl _); exact hm.symm
  rw [vbpUH_adj_iff, hmatch u₁ u₂, hmatch u₂ u₁, hnoOth (hu1 ▸ hmem p₁ hp1) (hu2 ▸ hmem p₂ hp2),
    hnoOth (hu2 ▸ hmem p₂ hp2) (hu1 ▸ hmem p₁ hp1), hiff hp1 hp2 hu1 hu2, hiff hp2 hp1 hu2 hu1]; constructor
  · rintro ((⟨h1, h2, h3, _⟩ | h | hf) | (⟨h1, h2, h3, _⟩ | h | hf))
    · exact absurd ⟨hu1 ▸ h1, hu2 ▸ h2, hu1 ▸ hu2 ▸ h3⟩ (hnc p₁ p₂ hp1 hp2)
    · exact Or.inl h
    · cases hf
    · exact absurd ⟨hu2 ▸ h1, hu1 ▸ h2, hu2 ▸ hu1 ▸ h3⟩ (hnc p₂ p₁ hp2 hp1)
    · exact Or.inr h
    · cases hf
  · rintro (h | h) <;> [exact Or.inl (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inl h))]
private theorem vbpUSpec_cinfo_elim {w L k₁ k₂ cid len pos : Nat} {x : Fin (vbpUNumV w L k₁ k₂)}
    (hx : (let C := (L + 1) * w; if x.1 < C then none else if x.1 < C + k₁ then
      (vbpUSpikePos C k₁ x.1).map fun p => (0, k₁, p)
      else (vbpUSpikePos (C + k₁) k₂ x.1).map fun p => (1, k₂, p)) = some (cid, len, pos)) :
    (cid = 0 ∧ len = k₁) ∨ (cid = 1 ∧ len = k₂) := by
  dsimp only at hx; split_ifs at hx
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx; rcases hx with ⟨_, _, rfl, rfl, _⟩; exact Or.inl ⟨rfl, rfl⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx; rcases hx with ⟨_, _, rfl, rfl, _⟩; exact Or.inr ⟨rfl, rfl⟩
private def vbpUSpec {w L k₁ k₂ : Nat} (hw : 0 < w) (hL : 0 < L)
    (hk1_3 : 3 ≤ k₁) (hk1_odd : k₁ % 2 = 1) (hk2_3 : 3 ≤ k₂) (hk2_odd : k₂ % 2 = 1) :
    BipartiteSpikedSpec (vbpUH w L k₁ k₂) where
  color v := decide ((v.1 / w) % 2 = 1)
  isCore v := decide (v.1 < (L + 1) * w)
  cycleInfo v := let C := (L + 1) * w
    if v.1 < C then none else if v.1 < C + k₁ then (vbpUSpikePos C k₁ v.1).map fun p => (0, k₁, p)
    else (vbpUSpikePos (C + k₁) k₂ v.1).map fun p => (1, k₂, p)
  attachVert cid := if cid = 0 then ⟨0, by change 0 < vbpUNumV w L k₁ k₂; dsimp [vbpUNumV]; nlinarith⟩
    else ⟨L * w, by change L * w < vbpUNumV w L k₁ k₂; dsimp [vbpUNumV]; nlinarith⟩
  cycleVert cid pos := let C := (L + 1) * w
    if cid = 0 then ⟨vbpUCycVert 0 k₁ C pos, by
      dsimp [C, vbpUNumV]; by_cases hp : pos ≤ k₁
      · exact Nat.lt_of_lt_of_le (vbpUCycVert_lt (by omega) hk1_3 hp) (by omega)
      · unfold vbpUCycVert; split_ifs <;> omega⟩
    else ⟨vbpUCycVert (L * w) k₂ (C + k₁) pos, by
      dsimp [C, vbpUNumV]; by_cases hp : pos ≤ k₂
      · exact Nat.lt_of_lt_of_le (vbpUCycVert_lt (by nlinarith) hk2_3 hp) (by omega)
      · unfold vbpUCycVert; split_ifs <;> omega⟩
  core_bipartite u v hu hv hadj := by
    simp only [decide_eq_true_eq] at hu hv; rw [vbpUH_adj_iff w L k₁ k₂ u v] at hadj
    have hns : ∀ a b : Fin (vbpUNumV w L k₁ k₂), a.1 < (L + 1) * w → b.1 < (L + 1) * w →
        vbpUAdjB w L k₁ k₂ a b = true → b.1 / w = a.1 / w + 1 := fun a b ha hb hab => by
      rcases (vbpUAdjB_true_iff hw hL hk1_3 hk2_3 a b).mp hab with ⟨_, _, hd, _⟩ | hs0 | hs1
      · exact hd
      · rw [vbpUSpikeAdjDir_not_both_lt (Nat.mul_pos (Nat.succ_pos L) hw) (le_refl _) hk1_3 ha hb] at hs0; cases hs0
      · rw [vbpUSpikeAdjDir_not_both_lt (by nlinarith) (by omega) hk2_3 ha hb] at hs1; cases hs1
    rcases hadj with h | h <;> [have := hns u v hu hv h; have := hns v u hv hu h] <;>
      (intro heq; simp only [decide_eq_decide] at heq; omega)
  nonCore_exists x hx := by
    simp only [decide_eq_false_iff_not] at hx; let C := (L + 1) * w
    have hCx : C ≤ x.1 := Nat.not_lt.mp hx; have hlt : x.1 < C + k₁ + k₂ := x.isLt; by_cases h1 : x.1 < C + k₁
    · exact ⟨0, k₁, if x.1 = C then 0 else x.1 - C + 1, by simp [C, hx, h1, vbpUSpikePos, hCx]⟩
    · exact ⟨1, k₂, if x.1 = C + k₁ then 0 else x.1 - (C + k₁) + 1,
        by simp [C, hx, h1, vbpUSpikePos, Nat.not_lt.mp h1, hlt]⟩
  nonCore_spec x cid len pos hci := by
    let C := (L + 1) * w; have hLwp : 0 < L * w := Nat.mul_pos hL hw
    have hCw : 0 < (L + 1) * w := Nat.mul_pos (Nat.succ_pos L) hw
    have hLwC : L * w < (L + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hxC : ¬ x.1 < C := fun hc => by dsimp only [C] at hc hci; simp [hc] at hci
    have mk_nc : ∀ {anc len off p : Nat} (ha : anc < vbpUNumV w L k₁ k₂)
        (hv : ∀ q, vbpUCycVert anc len off q < vbpUNumV w L k₁ k₂),
        3 ≤ len → len % 2 = 1 → p ≠ 1 → p ≤ len →
        x.1 = vbpUCycVert anc len off p → (p = len → ∀ wv : Fin (vbpUNumV w L k₁ k₂),
          (vbpUH w L k₁ k₂).adj x wv = true → wv.1 = vbpUCycVert anc len off 0) ∧
        (p = 0 → ∀ wv : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj x wv = true → wv.1 = anc ∨
          wv.1 = vbpUCycVert anc len off (len - 1) ∨ wv.1 = vbpUCycVert anc len off len) ∧
        (2 ≤ p → p < len → ∀ wv : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj x wv = true →
          wv.1 = (if p = 2 then anc else vbpUCycVert anc len off (p - 1)) ∨
          wv.1 = (if p + 1 = len then vbpUCycVert anc len off 0 else vbpUCycVert anc len off (p + 1))) →
        (decide (x.1 < C) = false ∧ 3 ≤ len ∧ len % 2 = 1 ∧ p ≠ 1 ∧ p ≤ len ∧
          x = ⟨vbpUCycVert anc len off p, hv p⟩ ∧
          (p = len → ∀ wv, (vbpUH w L k₁ k₂).adj x wv = true → wv = ⟨vbpUCycVert anc len off 0, hv 0⟩) ∧
          (p = 0 → ∀ wv, (vbpUH w L k₁ k₂).adj x wv = true → wv = ⟨anc, ha⟩ ∨
            wv = ⟨vbpUCycVert anc len off (len - 1), hv (len - 1)⟩ ∨ wv = ⟨vbpUCycVert anc len off len, hv len⟩) ∧
          (2 ≤ p → p < len → ∀ wv, (vbpUH w L k₁ k₂).adj x wv = true →
            wv = (if p = 2 then ⟨anc, ha⟩ else ⟨vbpUCycVert anc len off (p - 1), hv (p - 1)⟩) ∨
            wv = (if p + 1 = len then ⟨vbpUCycVert anc len off 0, hv 0⟩ else
              ⟨vbpUCycVert anc len off (p + 1), hv (p + 1)⟩))) :=
      fun {anc len off p} ha hv h3 hodd hp1 hpl hxv ho =>
        ⟨decide_eq_false hxC, h3, hodd, hp1, hpl, Fin.ext hxv, fun hl wv hwv => Fin.ext (ho.1 hl wv hwv),
          fun hz wv hwv => (ho.2.1 hz wv hwv).elim (fun h => Or.inl (Fin.ext h))
            (fun h => Or.inr (h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h)))),
          fun h2 hl wv hwv => (ho.2.2 h2 hl wv hwv).elim
            (fun h => Or.inl (by by_cases hp2 : p = 2 <;> simp only [hp2, ↓reduceIte] at h ⊢ <;> exact Fin.ext h))
            (fun h => Or.inr (by
              by_cases hp1' : p + 1 = len <;> simp only [hp1', ↓reduceIte] at h ⊢ <;> exact Fin.ext h))⟩
    dsimp only at hci; rw [ite_false'' hxC] at hci; by_cases h1 : x.1 < C + k₁
    · rw [ite_true'' h1] at hci; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hci
      rcases hci with ⟨p, hp_sp, rfl, rfl, rfl⟩
      obtain ⟨hp1, hpl, hxv⟩ := (vbpUSpikePos_some (anc := 0) (Nat.mul_pos (Nat.succ_pos L) hw) hk1_3).mp hp_sp
      exact mk_nc (by dsimp [vbpUNumV]; omega)
        (fun _ => by unfold vbpUCycVert; dsimp [C, vbpUNumV]; split_ifs <;> omega)
        hk1_3 hk1_odd hp1 hpl hxv (vbpUSpec_nonCore_aux hk1_3 hk2_3 hCw
          (by omega) (fun a b hb _ _ => by dsimp [C] at *; rcases hb with rfl | hb <;> omega)
          (vbpUAdjB_true_iff hw hL hk1_3 hk2_3) hxC ⟨Nat.not_lt.mp hxC, h1⟩ hp1 hpl hxv)
    · rw [ite_false'' h1] at hci; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hci
      rcases hci with ⟨p, hp_sp, rfl, rfl, rfl⟩
      obtain ⟨hp1, hpl, hxv⟩ := (vbpUSpikePos_some (anc := L * w) (by omega) hk2_3).mp hp_sp
      exact mk_nc (by dsimp [vbpUNumV]; omega)
        (fun _ => by unfold vbpUCycVert; dsimp [C, vbpUNumV]; split_ifs <;> omega)
        hk2_3 hk2_odd hp1 hpl hxv (vbpUSpec_nonCore_aux hk2_3 hk1_3 (by omega)
          hCw (fun a b hb _ _ => by dsimp [C] at *; rcases hb with rfl | hb <;> omega)
          (fun u v => (vbpUAdjB_true_iff hw hL hk1_3 hk2_3 u v).trans (or_congr_right or_comm))
          hxC ⟨Nat.not_lt.mp h1, x.isLt⟩ hp1 hpl hxv)
  cycleVert_one cid := by by_cases hc : cid = 0 <;> simp [hc, vbpUCycVert]
  attachVert_core cid := by simp only [decide_eq_true_eq]; split_ifs <;> nlinarith
  cycleVert_zero cid len pos x hci := by
    rcases vbpUSpec_cinfo_elim hci with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ <;> subst len
    · refine ⟨⟨(L + 1) * w, by dsimp [vbpUNumV]; omega⟩, ?_⟩
      dsimp only; rw [ite_false'' (Nat.lt_irrefl _), ite_true'' (by omega)]; simp [vbpUSpikePos, (by omega : 0 < k₁)]
    · refine ⟨⟨(L + 1) * w + k₁, by dsimp [vbpUNumV]; omega⟩, ?_⟩
      dsimp only; rw [ite_false'' (by omega : ¬ (L + 1) * w + k₁ < (L + 1) * w),
        ite_false'' (by omega : ¬ (L + 1) * w + k₁ < (L + 1) * w + k₁)]; simp [vbpUSpikePos, (by omega : 0 < k₂)]
  cycleVert_inj cid len p1 p2 hp1 hp2 hex heq := by
    obtain ⟨x, hx⟩ := hex; rcases vbpUSpec_cinfo_elim hx with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ <;> subst len
    · exact vbpUCycVert_inj (Nat.mul_pos (Nat.succ_pos L) hw) hk1_3 hp1 hp2 (congrArg Fin.val heq)
    · exact vbpUCycVert_inj (by nlinarith) hk2_3 hp1 hp2 (congrArg Fin.val heq)
  cycleVert_info cid len p hex hp1 hpL := by
    obtain ⟨x, hx⟩ := hex; let C := (L + 1) * w
    rcases vbpUSpec_cinfo_elim hx with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ <;> subst len
    · have hlt : vbpUCycVert 0 k₁ ((L + 1) * w) p < (L + 1) * w + k₁ := vbpUCycVert_lt (by omega) hk1_3 hpL
      have hge : ¬ vbpUCycVert 0 k₁ ((L + 1) * w) p < (L + 1) * w := by unfold vbpUCycVert; split_ifs <;> omega
      dsimp only; simp only [↓reduceIte]; rw [ite_false'' hge, ite_true'' hlt,
        (vbpUSpikePos_some (anc := 0) (Nat.mul_pos (Nat.succ_pos L) hw) hk1_3).mpr ⟨hp1, hpL, rfl⟩]; rfl
    · have hge1 : ¬ vbpUCycVert (L * w) k₂ ((L + 1) * w + k₁) p < (L + 1) * w := by
        unfold vbpUCycVert; split_ifs <;> omega
      have hge2 : ¬ vbpUCycVert (L * w) k₂ ((L + 1) * w + k₁) p < (L + 1) * w + k₁ := by
        unfold vbpUCycVert; split_ifs <;> omega
      dsimp only; rw [ite_false'' Nat.one_ne_zero, ite_false'' hge1, ite_false'' hge2,
        (vbpUSpikePos_some (anc := L * w) (off := (L + 1) * w + k₁) (by nlinarith) hk2_3).mpr ⟨hp1, hpL, rfl⟩]; rfl
  cycle_adj_iff cid len hex p1 p2 hp1 hp2 := by
    obtain ⟨x, hx⟩ := hex; let C := (L + 1) * w; have hLwp : 0 < L * w := Nat.mul_pos hL hw
    have hLwC : L * w < C := by dsimp [C]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hdisj : ∀ a b, (a = 0 ∨ (C ≤ a ∧ a < C + k₁)) → (b = L * w ∨ (C + k₁ ≤ b ∧ b < C + k₁ + k₂)) → a ≠ b :=
      fun a b ha hb => by rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega
    rcases vbpUSpec_cinfo_elim hx with ⟨rfl, hlen⟩ | ⟨rfl, hlen⟩ <;> subst len
    · exact vbpUSpec_cycAdj_aux hk1_3 hk2_3 (Nat.mul_pos (Nat.succ_pos L) hw)
        (by omega) (le_refl C) hdisj (vbpUAdjB_true_iff hw hL hk1_3 hk2_3) _ _ hp1 hp2 rfl rfl
    · exact vbpUSpec_cycAdj_aux hk2_3 hk1_3 (by omega) (Nat.mul_pos (Nat.succ_pos L) hw) (by omega)
        (fun a b ha hb => (hdisj b a hb ha).symm)
        (fun u v => (vbpUAdjB_true_iff hw hL hk1_3 hk2_3 u v).trans (or_congr_right or_comm)) _ _ hp1 hp2 rfl rfl
private def vbpUMap (w L k₁ k₂ : Nat) (hw : 0 < w) (f : Fin (L - 1) → Fin w) (v : Fin (vbpUNumV 1 L k₁ k₂)) :
    Fin (vbpUNumV w L k₁ k₂) :=
  if _ : v.1 < L + 1 then
    ⟨v.1 * w + (gridSlotPath hw L f v.1).1, by have := (gridSlotPath hw L f v.1).isLt; dsimp [vbpUNumV]; nlinarith⟩
  else ⟨(L + 1) * w + (v.1 - (L + 1)), by have := v.isLt; dsimp [vbpUNumV] at *; omega⟩
private theorem vbpUMap_cyc0 {w L k₁ k₂ : Nat} (hw : 0 < w) (_hL : 0 < L) (_hk1 : 3 ≤ k₁) (f : Fin (L - 1) → Fin w)
    {p : Nat} (_hp : p ≤ k₁) (hlt : vbpUCycVert 0 k₁ (L + 1) p < vbpUNumV 1 L k₁ k₂) :
    (vbpUMap w L k₁ k₂ hw f ⟨vbpUCycVert 0 k₁ (L + 1) p, hlt⟩).1 = vbpUCycVert 0 k₁ ((L + 1) * w) p := by
  dsimp only [vbpUMap, vbpUCycVert]; split_ifs <;> simp [gridSlotPath] <;> omega
private theorem vbpUMap_cyc1 {w L k₁ k₂ : Nat} (hw : 0 < w) (_hL : 0 < L) (_hk2 : 3 ≤ k₂) (f : Fin (L - 1) → Fin w)
    {p : Nat} (_hp : p ≤ k₂) (hlt : vbpUCycVert L k₂ (L + 1 + k₁) p < vbpUNumV 1 L k₁ k₂) :
    (vbpUMap w L k₁ k₂ hw f ⟨vbpUCycVert L k₂ (L + 1 + k₁) p, hlt⟩).1 =
      vbpUCycVert (L * w) k₂ ((L + 1) * w + k₁) p := by
  dsimp only [vbpUMap, vbpUCycVert]; split_ifs <;> simp [gridSlotPath] <;> omega
private theorem vbpUMap_hom_and_inj {w L k₁ k₂ : Nat} (hw : 0 < w) (hL : 0 < L) (hk1 : 3 ≤ k₁) (hk2 : 3 ≤ k₂)
    (f : Fin (L - 1) → Fin w) : isUGraphHomB (vbpUG L k₁ k₂) (vbpUH w L k₁ k₂) (vbpUMap w L k₁ k₂ hw f) = true ∧
      Function.Injective (vbpUMap w L k₁ k₂ hw f) := by
  have hdm : ∀ (q : Nat) (hq : q < L + 1),
      (vbpUMap w L k₁ k₂ hw f ⟨q, by dsimp [vbpUNumV]; omega⟩).1 < (L + 1) * w ∧
      (vbpUMap w L k₁ k₂ hw f ⟨q, by dsimp [vbpUNumV]; omega⟩).1 / w = q ∧
      (vbpUMap w L k₁ k₂ hw f ⟨q, by dsimp [vbpUNumV]; omega⟩).1 % w = (gridSlotPath hw L f q).1 := fun q hq => by
    have ha := (gridSlotPath hw L f q).isLt; simp only [vbpUMap, hq, ↓reduceDIte]
    exact ⟨by nlinarith, by rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt ha, Nat.add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩
  refine ⟨?_, fun u v heq => Fin.ext ?_⟩
  · dsimp only [isUGraphHomB]; rw [List.all_eq_true]; intro e he
    rw [vbpUH_adj_iff]; left
    simp only [vbpUAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hw, hL, hk1, hk2, and_self, true_and]
    dsimp only [vbpUG, vbpUGEdges, vbpUScaffPairs] at he
    rcases List.mem_append.mp he with he_c | he_s
    · simp only [hL, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at he_c; obtain ⟨t, rfl⟩ := he_c; left
      have ht := t.isLt; have hd1 := hdm t.1 (by omega); have hd2 := hdm (t.1 + 1) (by omega)
      refine ⟨⟨⟨⟨hd1.1, hd2.1⟩, by rw [hd2.2.1, hd1.2.1]⟩, ?_⟩, ?_⟩
      · rw [hd1.2.1, hd1.2.2]
        by_cases h0 : t.1 = 0 <;> [exact Or.inr (by simp [h0, gridSlotPath]); exact Or.inl (by omega)]
      · rw [hd2.2.1, hd2.2.2]
        by_cases hL1 : t.1 + 1 = L <;> [exact Or.inr (by simp [hL1, gridSlotPath]); exact Or.inl (by omega)]
    · simp only [hL, Nat.one_pos, hk1, hk2, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
        List.mem_map, List.mem_finRange, true_and, Nat.mul_one] at he_s
      rcases he_s with (rfl | ⟨p, rfl⟩) | (rfl | ⟨p, rfl⟩) <;> dsimp only
      · right; left; rw [vbpUMap_cyc0 hw hL hk1 f (Nat.zero_le _) (by dsimp [vbpUNumV, vbpUCycVert]; omega),
          vbpUMap_cyc0 hw hL hk1 f (le_refl k₁), vbpUSpikeAdjDir_iff (Nat.mul_pos (Nat.succ_pos L) hw) hk1]
        exact ⟨0, k₁, by omega, le_refl k₁, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · right; left; rw [vbpUMap_cyc0 hw hL hk1 f p.isLt.le (by dsimp [vbpUNumV, vbpUCycVert]; split_ifs <;> omega),
          vbpUMap_cyc0 hw hL hk1 f (Nat.mod_lt _ (by omega)).le,
          vbpUSpikeAdjDir_iff (Nat.mul_pos (Nat.succ_pos L) hw) hk1]
        exact ⟨p.1, (p.1 + 1) % k₁, by omega, (Nat.mod_lt _ (by omega)).le, rfl, rfl, Or.inr ⟨p.isLt, rfl⟩⟩
      · right; right; rw [vbpUMap_cyc1 hw hL hk2 f (Nat.zero_le _) (by dsimp [vbpUNumV, vbpUCycVert]; omega),
          vbpUMap_cyc1 hw hL hk2 f (le_refl k₂), vbpUSpikeAdjDir_iff (by nlinarith) hk2]
        exact ⟨0, k₂, by omega, le_refl k₂, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · right; right; rw [vbpUMap_cyc1 hw hL hk2 f p.isLt.le (by dsimp [vbpUNumV, vbpUCycVert]; split_ifs <;> omega),
          vbpUMap_cyc1 hw hL hk2 f (Nat.mod_lt _ (by omega)).le, vbpUSpikeAdjDir_iff (by nlinarith) hk2]
        exact ⟨p.1, (p.1 + 1) % k₂, by omega, (Nat.mod_lt _ (by omega)).le, rfl, rfl, Or.inr ⟨p.isLt, rfl⟩⟩
  · have hv := congrArg Fin.val heq
    by_cases hu : u.1 < L + 1 <;> by_cases hv' : v.1 < L + 1 <;> simp only [vbpUMap, hu, hv', ↓reduceDIte] at hv
    · exact (divModPairEq' (gridSlotPath hw L f u.1).isLt (gridSlotPath hw L f v.1).isLt hv).1
    · have := (gridSlotPath hw L f u.1).isLt; nlinarith
    · have := (gridSlotPath hw L f v.1).isLt; nlinarith
    · omega
private def vbpULvl (w L k₁ k₂ : Nat) (v : Fin (vbpUNumV w L k₁ k₂)) : Nat :=
  let C := (L + 1) * w; if v.1 < C then v.1 / w else if v.1 < C + k₁ then 0 else L
private theorem vbpU_rigidity {w L k₁ k₂ : Nat} (hw : 0 < w) (hL : 0 < L)
    (hk1_3 : 3 ≤ k₁) (hk1_odd : k₁ % 2 = 1) (hk2_3 : 3 ≤ k₂) (hk2_odd : k₂ % 2 = 1) (hk_ne : k₁ ≠ k₂)
    (φ : Fin (vbpUNumV 1 L k₁ k₂) → Fin (vbpUNumV w L k₁ k₂))
    (hhom : isUGraphHomB (vbpUG L k₁ k₂) (vbpUH w L k₁ k₂) φ = true) (hinj : Function.Injective φ) :
    ∃ f : Fin (L - 1) → Fin w, φ = vbpUMap w L k₁ k₂ hw f := by
  dsimp only [isUGraphHomB] at hhom; rw [List.all_eq_true] at hhom
  have hadj_hom : ∀ a b : Fin (vbpUNumV 1 L k₁ k₂),
      (vbpUG L k₁ k₂).adj a b = true → (vbpUH w L k₁ k₂).adj (φ a) (φ b) = true := fun a b hab => by
    rcases (UGraph.adj_eq_true_iff (vbpUG L k₁ k₂) a b).mp hab with h | h
    · exact hhom (a, b) h
    · rw [UGraph.adj_symm (vbpUH w L k₁ k₂)]; exact hhom (b, a) h
  have hadj_core : ∀ t : Fin L, (vbpUG L k₁ k₂).adj ⟨t.1, by dsimp [vbpUNumV]; omega⟩
      ⟨t.1 + 1, by dsimp [vbpUNumV]; omega⟩ = true := fun t => (UGraph.adj_eq_true_iff _ _ _).mpr (Or.inl
    (List.mem_append_left _ (by
      rw [dite_eq_left_of_eq_true (eq_true hL)]; exact List.mem_map.mpr ⟨t, List.mem_finRange _, rfl⟩)))
  let mk0 (p : Nat) (hp : p ≤ k₁) : Fin (vbpUNumV 1 L k₁ k₂) := ⟨vbpUCycVert 0 k₁ (L + 1) p, by
    dsimp [vbpUNumV]; exact Nat.lt_of_lt_of_le (vbpUCycVert_lt (by omega) hk1_3 hp) (by omega)⟩
  let mk1 (p : Nat) (hp : p ≤ k₂) : Fin (vbpUNumV 1 L k₁ k₂) := ⟨vbpUCycVert L k₂ (L + 1 + k₁) p, by
    dsimp [vbpUNumV]; exact Nat.lt_of_lt_of_le (vbpUCycVert_lt (by omega) hk2_3 hp) (by omega)⟩
  have hadj_sp0 : ∀ p₁ p₂ (h1 : p₁ ≤ k₁) (h2 : p₂ ≤ k₁), (p₁ < k₁ ∧ (p₁ + 1) % k₁ = p₂) ∨ (p₁ = 0 ∧ p₂ = k₁) →
      (vbpUG L k₁ k₂).adj (mk0 p₁ h1) (mk0 p₂ h2) = true := fun p₁ p₂ _ _ hc =>
    (UGraph.adj_eq_true_iff _ _ _).mpr (Or.inl (by
      dsimp only [vbpUG, vbpUGEdges, vbpUScaffPairs]
      simp only [hL, Nat.one_pos, hk1_3, hk2_3, and_self, ↓reduceDIte, Nat.mul_one]
      rcases hc with ⟨hp1, hm⟩ | ⟨rfl, rfl⟩
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨⟨p₁, hp1⟩, List.mem_finRange _, Prod.ext rfl (Fin.ext (by dsimp [mk0]; rw [hm]))⟩)))
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))))
  have hadj_sp1 : ∀ p₁ p₂ (h1 : p₁ ≤ k₂) (h2 : p₂ ≤ k₂), (p₁ < k₂ ∧ (p₁ + 1) % k₂ = p₂) ∨ (p₁ = 0 ∧ p₂ = k₂) →
      (vbpUG L k₁ k₂).adj (mk1 p₁ h1) (mk1 p₂ h2) = true := fun p₁ p₂ _ _ hc =>
    (UGraph.adj_eq_true_iff _ _ _).mpr (Or.inl (by
      dsimp only [vbpUG, vbpUGEdges, vbpUScaffPairs]
      simp only [hL, Nat.one_pos, hk1_3, hk2_3, and_self, ↓reduceDIte, Nat.mul_one]
      rcases hc with ⟨hp1, hm⟩ | ⟨rfl, rfl⟩
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨⟨p₁, hp1⟩, List.mem_finRange _, Prod.ext rfl (Fin.ext (by dsimp [mk1]; rw [hm]))⟩)))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))))
  let sp := vbpUSpec hw hL hk1_3 hk1_odd hk2_3 hk2_odd
  have hnot_leaf : ∀ (w1 w2 w3 : Fin (vbpUNumV 1 L k₁ k₂)), w2 ≠ w3 →
      (vbpUG L k₁ k₂).adj w1 w2 = true → (vbpUG L k₁ k₂).adj w1 w3 = true →
      ∀ cid' len', sp.cycleInfo (φ w1) = some (cid', len', len') → False := fun _ w2 w3 hne ha hb _ _ hno => by
    have hu := (sp.nonCore_spec _ _ _ _ hno).2.2.2.2.2.2.1 rfl
    exact hne (hinj ((hu _ (hadj_hom _ _ ha)).trans (hu _ (hadj_hom _ _ hb)).symm))
  let c0 : Fin (k₁ + 1) → Fin (vbpUNumV w L k₁ k₂) := fun p => φ (mk0 p.1 (Nat.lt_succ_iff.mp p.isLt))
  let w0 : Fin (vbpUNumV 1 L k₁ k₂) := ⟨1, by dsimp [vbpUNumV]; omega⟩
  let w0_nxt : Fin (vbpUNumV 1 L k₁ k₂) :=
    if _ : L = 1 then ⟨L + 1 + k₁, by dsimp [vbpUNumV]; omega⟩ else ⟨2, by dsimp [vbpUNumV]; omega⟩
  have hw0_nxt_adj : (vbpUG L k₁ k₂).adj w0 w0_nxt = true := by
    by_cases h1 : L = 1
    · dsimp only [w0_nxt]; rw [dite_eq_left_of_eq_true (eq_true h1)]; subst h1
      convert (UGraph.adj_symm (vbpUG 1 k₁ k₂) _ _).symm.trans (hadj_sp1 0 1 (by omega) (by omega)
        (Or.inl ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩)) using 2 <;> exact Fin.ext (by simp [w0, mk1, vbpUCycVert])
    · dsimp only [w0_nxt]; rw [dite_eq_right_of_eq_false (eq_false h1)]; exact hadj_core ⟨1, by omega⟩
  obtain ⟨cid0, ⟨z0, hz0⟩, h0_att, _, h0_leaf, h0_cyc⟩ := bipartite_spikedCycle_rigidity sp hk1_3 hk1_odd c0
    (fun a b h => Fin.ext (vbpUCycVert_inj (by omega) hk1_3 (by omega) (by omega) (congrArg Fin.val (hinj h))))
    (fun i => hadj_hom _ _
      (hadj_sp0 i.1 ((i.1 + 1) % k₁) i.isLt.le (Nat.mod_lt _ (by omega)).le (Or.inl ⟨i.isLt, rfl⟩)))
    (hadj_hom _ _ (hadj_sp0 0 k₁ (Nat.zero_le _) (le_refl _) (Or.inr ⟨rfl, rfl⟩)))
    (φ w0) (hadj_hom _ _ (hadj_core ⟨0, hL⟩))
    (fun i h => by
      have := congrArg Fin.val (hinj h); dsimp only [w0, mk0, vbpUCycVert] at this; split_ifs at this <;> omega)
    (hnot_leaf w0 ⟨0, by dsimp [vbpUNumV]; omega⟩ w0_nxt (fun heq => by
        dsimp only [w0_nxt] at heq; split_ifs at heq <;> (have := congrArg Fin.val heq; dsimp only at this; omega))
      (by rw [UGraph.adj_symm]; exact hadj_core ⟨0, hL⟩) hw0_nxt_adj)
  have hcid0_eq : cid0 = 0 := by rcases vbpUSpec_cinfo_elim hz0 with ⟨rfl, _⟩ | ⟨_, heq⟩; rfl; exact absurd heq hk_ne
  subst hcid0_eq
  let c1 : Fin (k₂ + 1) → Fin (vbpUNumV w L k₁ k₂) := fun p => φ (mk1 p.1 (Nat.lt_succ_iff.mp p.isLt))
  let w1 : Fin (vbpUNumV 1 L k₁ k₂) := ⟨L - 1, by dsimp [vbpUNumV]; omega⟩
  let w1_prv : Fin (vbpUNumV 1 L k₁ k₂) :=
    if _ : L = 1 then ⟨L + 1, by dsimp [vbpUNumV]; omega⟩ else ⟨L - 2, by dsimp [vbpUNumV]; omega⟩
  have hw1_prv_adj : (vbpUG L k₁ k₂).adj w1 w1_prv = true := by
    by_cases h1 : L = 1
    · dsimp only [w1_prv]; rw [dite_eq_left_of_eq_true (eq_true h1)]; subst h1
      convert (UGraph.adj_symm (vbpUG 1 k₁ k₂) _ _).symm.trans (hadj_sp0 0 1 (by omega) (by omega)
        (Or.inl ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩)) using 2 <;> exact Fin.ext (by simp [w1, mk0, vbpUCycVert])
    · dsimp only [w1_prv]; rw [dite_eq_right_of_eq_false (eq_false h1)]
      have hw1_eq : (⟨(⟨L - 2, by omega⟩ : Fin L).1 + 1, by dsimp [vbpUNumV]; omega⟩ : Fin _) = w1 :=
        Fin.ext (by dsimp [w1]; omega)
      rw [UGraph.adj_symm, ← hw1_eq]; exact hadj_core ⟨L - 2, by omega⟩
  have hw1_L_adj : (vbpUG L k₁ k₂).adj w1 ⟨L, by dsimp [vbpUNumV]; omega⟩ = true := by
    have hcore := hadj_core ⟨L - 1, by omega⟩
    change (vbpUG L k₁ k₂).adj w1 ⟨(⟨L - 1, by omega⟩ : Fin L).1 + 1, _⟩ = true at hcore
    convert hcore using 2; exact Fin.ext (by dsimp only; omega)
  have hc1_att_eq : mk1 1 (by omega) = ⟨L, by simp only [vbpUNumV, Nat.mul_one]; omega⟩ :=
    Fin.ext (by simp [mk1, vbpUCycVert])
  obtain ⟨cid1, ⟨z1, hz1⟩, hL_att, _, hL_leaf, hL_cyc⟩ := bipartite_spikedCycle_rigidity sp hk2_3 hk2_odd c1
    (fun a b h => Fin.ext (vbpUCycVert_inj (by omega) hk2_3 (by omega) (by omega) (congrArg Fin.val (hinj h))))
    (fun i => hadj_hom _ _
      (hadj_sp1 i.1 ((i.1 + 1) % k₂) i.isLt.le (Nat.mod_lt _ (by omega)).le (Or.inl ⟨i.isLt, rfl⟩)))
    (hadj_hom _ _ (hadj_sp1 0 k₂ (Nat.zero_le _) (le_refl _) (Or.inr ⟨rfl, rfl⟩)))
    (φ w1) (hadj_hom _ _ (by rw [hc1_att_eq, UGraph.adj_symm]; exact hw1_L_adj))
    (fun i h => by
      have := congrArg Fin.val (hinj h); dsimp only [w1, mk1, vbpUCycVert] at this; split_ifs at this <;> omega)
    (hnot_leaf w1 ⟨L, by dsimp [vbpUNumV]; omega⟩ w1_prv (fun heq => by
        dsimp only [w1_prv] at heq; split_ifs at heq <;> (have := congrArg Fin.val heq; dsimp only at this; omega))
      hw1_L_adj hw1_prv_adj)
  have hcid1_eq : cid1 = 1 := by
    rcases vbpUSpec_cinfo_elim hz1 with ⟨_, heq⟩ | ⟨rfl, _⟩; exact absurd heq hk_ne.symm; rfl
  subst hcid1_eq
  have hl0 : ∀ (a : Fin (vbpUNumV w L k₁ k₂)) x, x ≤ k₁ → a.1 = vbpUCycVert 0 k₁ ((L + 1) * w) x →
      vbpULvl w L k₁ k₂ a = 0 := fun a x _ hxa => by
    dsimp only [vbpULvl]; rw [hxa]; unfold vbpUCycVert; by_cases hx1 : x = 1
    · rw [ite_true'' hx1, ite_true'' (Nat.mul_pos (Nat.succ_pos L) hw)]; exact Nat.zero_div w
    · rw [ite_false'' hx1, ite_false'' (by split_ifs <;> omega), ite_true'' (by split_ifs <;> omega)]
  have hlL : ∀ (a : Fin (vbpUNumV w L k₁ k₂)) x, x ≤ k₂ → a.1 = vbpUCycVert (L * w) k₂ ((L + 1) * w + k₁) x →
      vbpULvl w L k₁ k₂ a = L := fun a x _ hxa => by
    dsimp only [vbpULvl]; rw [hxa]; unfold vbpUCycVert; by_cases hx1 : x = 1
    · rw [ite_true'' hx1, ite_true'' (by nlinarith : L * w < (L + 1) * w), Nat.mul_div_cancel L hw]
    · rw [ite_false'' hx1, ite_false'' (by split_ifs <;> omega), ite_false'' (by split_ifs <;> omega)]
  have hlvl_step : ∀ u v : Fin (vbpUNumV w L k₁ k₂), (vbpUH w L k₁ k₂).adj u v = true →
      vbpULvl w L k₁ k₂ u ≤ vbpULvl w L k₁ k₂ v + 1 ∧ vbpULvl w L k₁ k₂ v ≤ vbpULvl w L k₁ k₂ u + 1 := fun u v huv => by
    have hdir : ∀ a b : Fin (vbpUNumV w L k₁ k₂), vbpUAdjB w L k₁ k₂ a b = true →
        vbpULvl w L k₁ k₂ a ≤ vbpULvl w L k₁ k₂ b + 1 ∧
        vbpULvl w L k₁ k₂ b ≤ vbpULvl w L k₁ k₂ a + 1 := fun a b hab => by
      simp only [vbpUAdjB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
      rcases hab with ⟨⟨⟨⟨ha, hb⟩, _⟩, _⟩, _⟩ | ⟨_, h0 | h1⟩
      · dsimp [vbpULvl]; rw [ite_true'' ha, ite_true'' hb]; omega
      · obtain ⟨x, y, hx, hy, hxa, hyb, _⟩ := (vbpUSpikeAdjDir_iff (Nat.mul_pos (Nat.succ_pos L) hw) hk1_3).mp h0
        rw [hl0 a x hx hxa, hl0 b y hy hyb]; omega
      · obtain ⟨x, y, hx, hy, hxa, hyb, _⟩ := (vbpUSpikeAdjDir_iff (by nlinarith) hk2_3).mp h1
        rw [hlL a x hx hxa, hlL b y hy hyb]; omega
    rw [vbpUH_adj_iff] at huv; rcases huv with h | h <;> [exact hdir u v h; exact (hdir v u h).symm]
  have hphi0 : φ ⟨0, by dsimp [vbpUNumV]; omega⟩ = ⟨0, by dsimp [vbpUNumV]; nlinarith⟩ :=
    (congrArg φ (Fin.ext (by simp [mk0, vbpUCycVert]))).trans (h0_att.trans (Fin.ext (by simp [sp, vbpUSpec])))
  have hphiL : φ ⟨L, by dsimp [vbpUNumV]; omega⟩ = ⟨L * w, by dsimp [vbpUNumV]; nlinarith⟩ :=
    (congrArg φ (Fin.ext (by simp [mk1, vbpUCycVert]))).trans (hL_att.trans (Fin.ext (by simp [sp, vbpUSpec])))
  have vlt : ∀ q, q ≤ L → q < vbpUNumV 1 L k₁ k₂ := fun q _ => by dsimp [vbpUNumV]; omega
  have hlvl_ub : ∀ t (ht : t ≤ L), vbpULvl w L k₁ k₂ (φ ⟨t, vlt t ht⟩) ≤ t := fun t => by
    induction t with
    | zero => intro _; rw [hphi0]; dsimp [vbpULvl]; rw [ite_true'' (Nat.mul_pos (Nat.succ_pos L) hw), Nat.zero_div]
    | succ t ih =>
        intro ht; have := (hlvl_step _ _ (hadj_hom _ _ (hadj_core ⟨t, by omega⟩))).2
        dsimp only at this; have := ih (by omega); omega
  have hlvl_lb : ∀ d (hd : d ≤ L), L - d ≤ vbpULvl w L k₁ k₂ (φ ⟨L - d, vlt _ (Nat.sub_le L d)⟩) := fun d => by
    induction d with
    | zero =>
        intro _; rw [show (⟨L - 0, vlt _ (Nat.sub_le L 0)⟩ : Fin _) = ⟨L, by dsimp [vbpUNumV]; omega⟩ from
          Fin.ext (Nat.sub_zero L), hphiL]
        simp [vbpULvl, (by nlinarith : L * w < (L + 1) * w), Nat.mul_div_cancel L hw]
    | succ d ih =>
        intro hd; have had := (hlvl_step _ _ (hadj_hom _ _ (hadj_core ⟨L - (d + 1), by omega⟩))).2
        dsimp only at had
        rw [show (⟨L - (d + 1) + 1, by dsimp [vbpUNumV]; omega⟩ : Fin _) = ⟨L - d, vlt _ (Nat.sub_le L d)⟩ from
          Fin.ext (by dsimp only; omega)] at had; have := ih (by omega); omega
  have hcore_lt : ∀ t (ht : t ≤ L), (φ ⟨t, vlt t ht⟩).1 < (L + 1) * w ∧ (φ ⟨t, vlt t ht⟩).1 / w = t := fun t ht => by
    by_cases ht0 : t = 0; · subst ht0; rw [hphi0]; exact ⟨by nlinarith, Nat.zero_div w⟩
    · by_cases htL : t = L; · subst t; rw [hphiL]; exact ⟨by nlinarith, Nat.mul_div_cancel L hw⟩
      · have hlv : vbpULvl w L k₁ k₂ (φ ⟨t, vlt t ht⟩) = t := by
          have hub := hlvl_ub t ht; have h2 := hlvl_lb (L - t) (by omega)
          rw [show (⟨L - (L - t), vlt _ (Nat.sub_le L (L - t))⟩ : Fin _) = ⟨t, vlt t ht⟩ from
            Fin.ext (Nat.sub_sub_self ht)] at h2; omega
        dsimp only [vbpULvl] at hlv; split_ifs at hlv with hlt <;> omega
  let f : Fin (L - 1) → Fin w := fun i => ⟨(φ ⟨i.1 + 1, vlt _ (by omega)⟩).1 % w, Nat.mod_lt _ hw⟩
  refine ⟨f, funext fun v => Fin.ext ?_⟩; have hvlt := v.isLt; simp only [vbpUNumV, Nat.mul_one] at hvlt
  by_cases hvC : v.1 < L + 1
  · have hc := hcore_lt v.1 (by omega)
    have hmod_slot : (φ v).1 % w = (gridSlotPath hw L f v.1).1 := by
      dsimp only [gridSlotPath]; split_ifs with hv0 hvl
      · rw [show v = ⟨0, by dsimp [vbpUNumV]; omega⟩ from Fin.ext hv0, hphi0]; exact Nat.zero_mod w
      · exact congrArg (fun z : Fin (vbpUNumV 1 L k₁ k₂) => (φ z).1 % w) (Fin.ext (by dsimp only; omega))
      · rw [show v = ⟨L, by dsimp [vbpUNumV]; omega⟩ from Fin.ext (by dsimp only; omega), hphiL]
        exact Nat.mul_mod_left L w
    simp only [vbpUMap, hvC, ↓reduceDIte]; rw [show (⟨v.1, vlt v.1 (by omega)⟩ : Fin _) = v from Fin.ext rfl] at hc
    calc (φ v).1 = w * ((φ v).1 / w) + (φ v).1 % w := (Nat.div_add_mod (φ v).1 w).symm
      _ = v.1 * w + (gridSlotPath hw L f v.1).1 := by rw [hc.2, hmod_slot, Nat.mul_comm]
  · simp only [vbpUMap, hvC, ↓reduceDIte]
    by_cases hv1 : v.1 < L + 1 + k₁
    · let p0 := if v.1 = L + 1 then 0 else v.1 - (L + 1) + 1
      obtain ⟨hp1, hpl, hvv⟩ := (vbpUSpikePos_some (anc := 0) (by omega) hk1_3).mp
        (show vbpUSpikePos (L + 1) k₁ v.1 = some p0 from
          by rw [vbpUSpikePos, ite_true'' (⟨Nat.not_lt.mp hvC, hv1⟩ : L + 1 ≤ v.1 ∧ v.1 < L + 1 + k₁)])
      have hpc : (φ (mk0 p0 hpl)).1 = vbpUCycVert 0 k₁ ((L + 1) * w) p0 := by
        by_cases hpk : p0 = k₁
        · rw [show mk0 p0 hpl = mk0 k₁ (le_refl k₁) from Fin.ext (by simp [mk0, hpk]), hpk]
          simpa [c0, sp, vbpUSpec] using congrArg Fin.val h0_leaf
        · simpa [c0, sp, vbpUSpec] using congrArg Fin.val (h0_cyc ⟨p0, by omega⟩)
      rw [(congrArg (fun z => (φ z).1) (Fin.ext hvv)).trans hpc, hvv]; unfold vbpUCycVert; split_ifs <;> omega
    · let p1 := if v.1 = L + 1 + k₁ then 0 else v.1 - (L + 1 + k₁) + 1
      obtain ⟨hp1, hpl, hvv⟩ := (vbpUSpikePos_some (anc := L) (by omega) hk2_3).mp
        (show vbpUSpikePos (L + 1 + k₁) k₂ v.1 = some p1 from
          by rw [vbpUSpikePos, ite_true'' (⟨Nat.not_lt.mp hv1, hvlt⟩ : L + 1 + k₁ ≤ v.1 ∧ v.1 < L + 1 + k₁ + k₂)])
      have hpc : (φ (mk1 p1 hpl)).1 = vbpUCycVert (L * w) k₂ ((L + 1) * w + k₁) p1 := by
        by_cases hpk : p1 = k₂
        · rw [show mk1 p1 hpl = mk1 k₂ (le_refl k₂) from Fin.ext (by simp [mk1, hpk]), hpk]
          simpa [c1, sp, vbpUSpec] using congrArg Fin.val hL_leaf
        · simpa [c1, sp, vbpUSpec] using congrArg Fin.val (hL_cyc ⟨p1, by omega⟩)
      rw [(congrArg (fun z => (φ z).1) (Fin.ext hvv)).trans hpc, hvv]; unfold vbpUCycVert; split_ifs <;> omega
private def vbpUCoreVert (w L k₁ k₂ : Nat) (t : Nat) (a : Fin w) : Fin (vbpUNumV w L k₁ k₂) :=
  if _ : t ≤ L then ⟨t * w + a.1, by have := a.isLt; dsimp [vbpUNumV]; nlinarith⟩
  else ⟨0, by have := a.isLt; dsimp [vbpUNumV]; nlinarith⟩
private theorem vbpUCoreVert_div_mod {w L k₁ k₂ : Nat} (hw : 0 < w) {t : Nat} (ht : t ≤ L) (a : Fin w) :
    (vbpUCoreVert w L k₁ k₂ t a).1 / w = t ∧ (vbpUCoreVert w L k₁ k₂ t a).1 % w = a.1 := by
  rw [show (vbpUCoreVert w L k₁ k₂ t a).1 = t * w + a.1 by simp [vbpUCoreVert, ht]]
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt a.isLt, Nat.add_zero],
    by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]⟩
private def vbpUScaffProd (S : Type) [CommRing S] (w L k₁ k₂ : Nat)
    (y : Fin (vbpUNumV w L k₁ k₂ * vbpUNumV w L k₁ k₂) → S) : S :=
  ((vbpUScaffPairs w L k₁ k₂).map fun e => y (uEdgeVar (vbpUNumV w L k₁ k₂) e.1 e.2)).prod
private theorem vbpUScaffPairs_max_ge {w L k₁ k₂ : Nat} (hw : 0 < w) (hL : 0 < L) (hk1 : 3 ≤ k₁) (hk2 : 3 ≤ k₂) :
    ∀ e ∈ vbpUScaffPairs w L k₁ k₂, (L + 1) * w ≤ max e.1.1 e.2.1 := by
  intro e he; dsimp only [vbpUScaffPairs] at he
  simp only [hw, hL, hk1, hk2, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_finRange, true_and] at he
  have h1 : ∀ (anc len off : Nat) {p : Nat}, (L + 1) * w ≤ off → p ≠ 1 → (L + 1) * w ≤ vbpUCycVert anc len off p :=
    fun _ _ _ _ _ => by unfold vbpUCycVert; split_ifs <;> omega
  rcases he with (rfl | ⟨p, rfl⟩) | (rfl | ⟨p, rfl⟩)
  · exact le_trans (h1 0 k₁ ((L + 1) * w) (p := 0) (le_refl _) (by decide)) (le_max_left _ _)
  · by_cases hp1 : p.1 = 1
    · exact le_trans (h1 0 k₁ _ (le_refl _) (by rw [hp1, Nat.mod_eq_of_lt (by omega : 2 < k₁)]; omega))
        (le_max_right _ _)
    · exact le_trans (h1 0 k₁ _ (le_refl _) hp1) (le_max_left _ _)
  · exact le_trans (h1 (L * w) k₂ ((L + 1) * w + k₁) (p := 0) (Nat.le_add_right _ _) (by decide)) (le_max_left _ _)
  · by_cases hp1 : p.1 = 1
    · exact le_trans (h1 (L * w) k₂ _ (by omega) (by rw [hp1, Nat.mod_eq_of_lt (by omega : 2 < k₂)]; omega))
        (le_max_right _ _)
    · exact le_trans (h1 (L * w) k₂ _ (by omega) hp1) (le_max_left _ _)
private theorem vbpU_hom_monomial_factor {S : Type} [CommRing S] {w L k₁ k₂ : Nat}
    (hw : 0 < w) (hL : 0 < L) (hk1 : 3 ≤ k₁) (hk2 : 3 ≤ k₂) (f : Fin (L - 1) → Fin w)
    (y : Fin (vbpUNumV w L k₁ k₂ * vbpUNumV w L k₁ k₂) → S) :
    uHomMonomial (vbpUG L k₁ k₂) (vbpUMap w L k₁ k₂ hw f) y = vbpUScaffProd S w L k₁ k₂ y *
      ((List.finRange L).map fun t : Fin L => y (uEdgeVar (vbpUNumV w L k₁ k₂)
        (vbpUCoreVert w L k₁ k₂ t.1 (gridSlotPath hw L f t.1))
        (vbpUCoreVert w L k₁ k₂ (t.1 + 1) (gridSlotPath hw L f (t.1 + 1))))).prod := by
  have hmk0 : ∀ p (hp : p ≤ k₁) (h1 : vbpUCycVert 0 k₁ (L + 1) p < vbpUNumV 1 L k₁ k₂)
      (h2 : vbpUCycVert 0 k₁ ((L + 1) * w) p < vbpUNumV w L k₁ k₂),
      vbpUMap w L k₁ k₂ hw f ⟨_, h1⟩ = ⟨_, h2⟩ := fun _ hp h1 _ => Fin.ext (vbpUMap_cyc0 (k₂ := k₂) hw hL hk1 f hp h1)
  have hmk1 : ∀ p (hp : p ≤ k₂) (h1 : vbpUCycVert L k₂ (L + 1 + k₁) p < vbpUNumV 1 L k₁ k₂)
      (h2 : vbpUCycVert (L * w) k₂ ((L + 1) * w + k₁) p < vbpUNumV w L k₁ k₂),
      vbpUMap w L k₁ k₂ hw f ⟨_, h1⟩ = ⟨_, h2⟩ := fun _ hp h1 _ => Fin.ext (vbpUMap_cyc1 (k₁ := k₁) hw hL hk2 f hp h1)
  have hsc : (vbpUScaffPairs 1 L k₁ k₂).map (fun e => (vbpUMap w L k₁ k₂ hw f e.1, vbpUMap w L k₁ k₂ hw f e.2)) =
      vbpUScaffPairs w L k₁ k₂ := by
    dsimp only [vbpUScaffPairs]
    simp only [Nat.one_pos, hw, hL, hk1, hk2, and_self, ↓reduceDIte, List.map_append, List.map_cons,
      List.map_map, Function.comp_def, Nat.mul_one]
    exact congrArg₂ (· ++ ·)
      (congrArg₂ List.cons (Prod.ext (hmk0 0 (Nat.zero_le _) _ _) (hmk0 k₁ (le_refl _) _ _))
        (List.map_congr_left fun p _ => Prod.ext (hmk0 p.1 p.isLt.le _ _) (hmk0 _ (Nat.mod_lt _ (by omega)).le _ _)))
      (congrArg₂ List.cons (Prod.ext (hmk1 0 (Nat.zero_le _) _ _) (hmk1 k₂ (le_refl _) _ _))
        (List.map_congr_left fun p _ => Prod.ext (hmk1 p.1 p.isLt.le _ _) (hmk1 _ (Nat.mod_lt _ (by omega)).le _ _)))
  unfold uHomMonomial vbpUScaffProd; dsimp only [vbpUG, vbpUGEdges]
  rw [List.map_append, List.prod_append, mul_comm]; congr 1
  · rw [show ((vbpUScaffPairs 1 L k₁ k₂).map fun e => y (uEdgeVar _ (vbpUMap _ _ _ _ hw f e.1)
        (vbpUMap _ _ _ _ hw f e.2))) = ((vbpUScaffPairs 1 L k₁ k₂).map fun e =>
        (vbpUMap _ _ _ _ hw f e.1, vbpUMap _ _ _ _ hw f e.2)).map fun e => y (uEdgeVar _ e.1 e.2) by
      rw [List.map_map]; rfl, hsc]
  · simp only [hL, ↓reduceDIte, List.map_map, Function.comp_def]
    refine congrArg List.prod (List.map_congr_left fun t _ => ?_); have ht := t.isLt
    have hmv : ∀ q (hq1 : q < vbpUNumV 1 L k₁ k₂) (hq2 : q ≤ L),
        vbpUMap w L k₁ k₂ hw f ⟨q, hq1⟩ = vbpUCoreVert w L k₁ k₂ q (gridSlotPath hw L f q) := fun q hq1 hq2 =>
      Fin.ext (by simp [vbpUMap, vbpUCoreVert, (by omega : q < L + 1), hq2])
    rw [hmv t.1 _ (by omega), hmv (t.1 + 1) _ (by omega)]
private theorem vbpU_eval_eq_gridDP {S : Type} [CommRing S] {w L k₁ k₂ : Nat} (hw : 0 < w) (hL : 0 < L)
    (hk1_3 : 3 ≤ k₁) (hk1_odd : k₁ % 2 = 1) (hk2_3 : 3 ≤ k₂) (hk2_odd : k₂ % 2 = 1) (hk_ne : k₁ ≠ k₂)
    (y : Fin (vbpUNumV w L k₁ k₂ * vbpUNumV w L k₁ k₂) → S) : injHomPoly S (vbpUG L k₁ k₂) (vbpUH w L k₁ k₂) y =
      vbpUScaffProd S w L k₁ k₂ y * gridDP w (fun t a b => if _ : t < L then
        y (uEdgeVar (vbpUNumV w L k₁ k₂)
          (vbpUCoreVert w L k₁ k₂ t a) (vbpUCoreVert w L k₁ k₂ (t + 1) b)) else 0) L ⟨0, hw⟩ := by
  let vmap : (Fin (L - 1) → Fin w) → (Fin (vbpUNumV 1 L k₁ k₂) → Fin (vbpUNumV w L k₁ k₂)) := vbpUMap w L k₁ k₂ hw
  have hmap_inj : Function.Injective vmap := fun f₁ f₂ heq => funext fun i => by
    have hi := i.isLt; have hv := congrArg Fin.val (congrFun heq ⟨i.1 + 1, by dsimp [vbpUNumV]; omega⟩)
    simp only [vmap, vbpUMap, (by omega : i.1 + 1 < L + 1), ↓reduceDIte] at hv
    exact Fin.ext (by simpa [gridSlotPath, (by omega : i.1 + 1 < L)] using
      (divModPairEq' (gridSlotPath hw L f₁ (i.1 + 1)).isLt (gridSlotPath hw L f₂ (i.1 + 1)).isLt hv).2)
  have hperm : (injHomList (vbpUG L k₁ k₂) (vbpUH w L k₁ k₂)).Perm ((allFinFns (L - 1) w).map vmap) := by
    refine (List.perm_ext_iff_of_nodup (mem_injHomList_iff _ _ fun _ => ⟨0, by dsimp [vbpUNumV]; nlinarith⟩).2
        ((allFinFns_mem_and_nodup (L - 1) w).2.map hmap_inj)).mpr fun φ => ?_
    rw [(mem_injHomList_iff _ _ φ).1, List.mem_map]
    exact ⟨fun ⟨h, hi⟩ => let ⟨f, hf⟩ := vbpU_rigidity hw hL hk1_3 hk1_odd hk2_3 hk2_odd hk_ne φ h hi
        ⟨f, (allFinFns_mem_and_nodup _ _).1 f, hf.symm⟩, fun ⟨f, _, hf⟩ => hf ▸ vbpUMap_hom_and_inj hw hL hk1_3 hk2_3 f⟩
  unfold injHomPoly
  rw [list_sum_perm_eq hperm (fun φ => uHomMonomial (vbpUG L k₁ k₂) φ y), List.map_map, gridDP_eq_sum_allFinFns hw hL]
  have hcongr : ((allFinFns (L - 1) w).map ((fun φ => uHomMonomial (vbpUG L k₁ k₂) φ y) ∘ vmap)).sum =
      ((allFinFns (L - 1) w).map fun f => vbpUScaffProd S w L k₁ k₂ y * ((List.finRange L).map fun t : Fin L =>
        if _ : t.1 < L then y (uEdgeVar (vbpUNumV w L k₁ k₂) (vbpUCoreVert w L k₁ k₂ t.1 (gridSlotPath hw L f t.1))
          (vbpUCoreVert w L k₁ k₂ (t.1 + 1) (gridSlotPath hw L f (t.1 + 1)))) else 0).prod).sum :=
    congrArg List.sum (List.map_congr_left fun f _ => by
      change uHomMonomial (vbpUG L k₁ k₂) (vbpUMap w L k₁ k₂ hw f) y = _
      rw [vbpU_hom_monomial_factor hw hL hk1_3 hk2_3 f y]
      congr 1; congr 1; exact List.map_congr_left fun t _ => by simp [t.isLt])
  rw [hcongr]; exact (list_mul_sum _ _ _).symm

/-- **`CLV18` Theorem 28 Pattern Family (`IH`, Undirected `VBP` Homomorphism Polynomials):**
Spiked undirected layered-grid injective homomorphism family `f_{G_{n+1,k₁,k₂}, H_{n+1,n+1,k₁,k₂}, IH}` over `R`
for odd cycle lengths `k₁, k₂ ≥ 3` (`k₁ ≠ k₂`). -/
def clv18VBPIHFamily (R : Type) [CommRing R] (k₁ k₂ : Nat) : PolyFamily R :=
  injHomPolyFamily R (fun n => vbpUG (n + 1) k₁ k₂) (fun n => vbpUH (n + 1) (n + 1) k₁ k₂)
/-- **`CLV18` Theorem 28 (`VBP`-Completeness of Undirected `IH`, `[CLV18-E3]`):**
For every `[CommRing R]` and distinct odd `k₁, k₂ ≥ 3`, `clv18VBPIHFamily R k₁ k₂` is
`p`-projection bi-equivalent to `immFamily R` (`≡_p`) and `IsVBPComplete R`. -/
theorem clv18_theorem28_vbp_complete_ih (R : Type) [CommRing R] {k₁ k₂ : Nat}
    (hk1_3 : 3 ≤ k₁) (hk1_odd : k₁ % 2 = 1) (hk2_3 : 3 ≤ k₂) (hk2_odd : k₂ % 2 = 1) (hk_ne : k₁ ≠ k₂) :
    IsPPolyEquiv R (clv18VBPIHFamily R k₁ k₂) (immFamily R) ∧ IsVBPComplete R (clv18VBPIHFamily R k₁ k₂) := by
  have hin : InVBP R (clv18VBPIHFamily R k₁ k₂) := by
    let eAt (n t : Nat) (a b : Fin (n + 1)) :
        PProjAtom R (vbpUNumV (n + 1) (n + 1) k₁ k₂ * vbpUNumV (n + 1) (n + 1) k₁ k₂) :=
      if _ : t < n + 1 then .var (uEdgeVar (vbpUNumV (n + 1) (n + 1) k₁ k₂)
        (vbpUCoreVert (n + 1) (n + 1) k₁ k₂ t a) (vbpUCoreVert (n + 1) (n + 1) k₁ k₂ (t + 1) b)) else .const 0
    let pref (n : Nat) : List (PProjAtom R (vbpUNumV (n + 1) (n + 1) k₁ k₂ * vbpUNumV (n + 1) (n + 1) k₁ k₂)) :=
      (vbpUScaffPairs (n + 1) (n + 1) k₁ k₂).map fun e => .var (uEdgeVar (vbpUNumV (n + 1) (n + 1) k₁ k₂) e.1 e.2)
    have hpref_len : ∀ n, (pref n).length = k₁ + k₂ + 2 := fun n => by
      dsimp only [pref, vbpUScaffPairs]; simp only [Nat.succ_pos, hk1_3, hk2_3, and_self, ↓reduceDIte,
        List.length_append, List.length_cons, List.length_map, List.length_finRange]; omega
    refine ⟨⟨(k₁ + k₂ + 1) ^ 2, 4, fun n => by
        change vbpUNumV (n + 1) (n + 1) k₁ k₂ * vbpUNumV (n + 1) (n + 1) k₁ k₂ ≤ _
        have hk_le : k₁ + k₂ ≤ (k₁ + k₂) * (n + 2) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
        have hN : vbpUNumV (n + 1) (n + 1) k₁ k₂ ≤ (k₁ + k₂ + 1) * (n + 2) ^ 2 := by
          dsimp only [vbpUNumV]; nlinarith [sq (n + 2)]
        exact (Nat.mul_le_mul hN hN).trans_eq (by ring)⟩,
      fun n => gridDPToABP (n + 1) (n + 1) (eAt n) (pref n), k₁ + k₂ + 12, 3,
      fun n => (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1)
        (Nat.succ_pos n) (eAt n) (pref n) (RingHom.id R) (fun _ => 0)).1,
      fun n => by
        have h1 := (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1)
          (Nat.succ_pos n) (eAt n) (pref n) (RingHom.id R) (fun _ => 0)).2.1
        rw [hpref_len n] at h1; have h8 : 8 ≤ (n + 2) ^ 3 := by nlinarith [sq (n + 2)]
        have hk_le : 2 * (k₁ + k₂) ≤ (k₁ + k₂) * (n + 2) ^ 3 := by nlinarith
        exact h1.trans (by nlinarith [sq (n + 2), sq (n + 1)]),
      fun {S} _ ι n y => by
        let y' : Fin (vbpUNumV (n + 1) (n + 1) k₁ k₂ * vbpUNumV (n + 1) (n + 1) k₁ k₂) → S := y
        have h := (gridDPToABP_wf_and_eval (w := n + 1) (L := n + 1) (Nat.succ_pos n) (eAt n) (pref n) ι y').2.2
        rw [(by dsimp only [pref, vbpUScaffProd]; rw [List.map_map]; rfl :
          ((pref n).map (PProjAtom.eval ι y')).prod = vbpUScaffProd S (n + 1) (n + 1) k₁ k₂ y')] at h
        have hn1 : 0 < n + 1 := Nat.succ_pos n; change (gridDPToABP (n + 1) (n + 1) (eAt n) (pref n)).evalRing ι y' =
          injHomPoly S (vbpUG (n + 1) k₁ k₂) (vbpUH (n + 1) (n + 1) k₁ k₂) y'
        rw [h, vbpU_eval_eq_gridDP hn1 hn1 hk1_3 hk1_odd hk2_3 hk2_odd hk_ne y']
        exact congrArg (vbpUScaffProd S (n + 1) (n + 1) k₁ k₂ y' * ·)
          (gridDP_congr (n + 1) _ _ (n + 1) (fun t ht a b => by simp only [eAt, ht, ↓reduceDIte, PProjAtom.eval]) _)⟩
  have himm : IsPProjection R (immFamily R) (clv18VBPIHFamily R k₁ k₂) := by
    let σ : (n : Nat) → Fin ((vbpUH (n + 1) (n + 1) k₁ k₂).numV * (vbpUH (n + 1) (n + 1) k₁ k₂).numV) →
        PProjAtom R ((immFamily R).numVars n) := fun n idx =>
      let w := n + 1; let N := vbpUNumV w w k₁ k₂; let C := (w + 1) * w; let u0 := idx.1 / N; let v0 := idx.1 % N
      if v0 < C then if v0 / w = u0 / w + 1 then immEdgeAtom R n (u0 / w) (u0 % w) (v0 % w) else .const 0
      else if (vbpUScaffPairs w w k₁ k₂).any (fun e => uEdgeVar N e.1 e.2 == idx) then .const 1 else .const 0
    refine ⟨id, σ, ⟨1, 1, fun _ => by simp⟩, fun {S} _ ι n x => ?_⟩
    change injHomPoly S (vbpUG (n + 1) k₁ k₂) (vbpUH (n + 1) (n + 1) k₁ k₂) (fun j => (σ n j).eval ι x) = _
    let w := n + 1; let N := vbpUNumV w w k₁ k₂; let C := (w + 1) * w
    have hw : 0 < w := Nat.succ_pos n; have hN : 0 < N := by dsimp [N, vbpUNumV]; nlinarith
    have hsc : vbpUScaffProd S (n + 1) (n + 1) k₁ k₂ (fun j => (σ n j).eval ι x) = 1 := by
      unfold vbpUScaffProd; refine List.prod_eq_one fun s hs => ?_
      simp only [List.mem_map] at hs; obtain ⟨e, he, rfl⟩ := hs
      have hmod : (uEdgeVar N e.1 e.2).1 % N = max e.1.1 e.2.1 := by
        dsimp only [uEdgeVar]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (max_lt e.1.isLt e.2.isLt)]
      change (σ n (uEdgeVar N e.1 e.2)).eval ι x = 1; dsimp only [σ]
      rw [ite_false'' (hmod ▸ Nat.not_lt.mpr (vbpUScaffPairs_max_ge hw hw hk1_3 hk2_3 e he)),
        ite_true'' (List.any_eq_true.mpr ⟨e, he, beq_self_eq_true (uEdgeVar N e.1 e.2)⟩)]; simp [PProjAtom.eval]
    rw [vbpU_eval_eq_gridDP hw hw hk1_3 hk1_odd hk2_3 hk2_odd hk_ne (fun j => (σ n j).eval ι x), hsc, one_mul]
    refine (gridDP_congr (n + 1) _ (fun t a b => (immEdgeAtom R n t a.1 b.1).eval ι x) (n + 1)
      (fun t ht a b => ?_) ⟨0, hw⟩).trans (gridDP_immEdgeAtom_eq ι n x)
    let u := vbpUCoreVert w w k₁ k₂ t a; let v := vbpUCoreVert w w k₁ k₂ (t + 1) b
    have hu_eq : u.1 = t * w + a.1 := by simp [u, vbpUCoreVert, (by omega : t ≤ w)]
    have hv_eq : v.1 = (t + 1) * w + b.1 := by simp [v, vbpUCoreVert, (by omega : t + 1 ≤ w)]
    have hvC : v.1 < C := by rw [hv_eq]; have := b.isLt; dsimp [C, w] at *; nlinarith
    obtain ⟨hd, hm⟩ := uEdgeVar_div_mod (by rw [hu_eq, hv_eq, Nat.succ_mul]; have := a.isLt; omega : u.1 ≤ v.1)
    have hud := vbpUCoreVert_div_mod (L := w) (k₁ := k₁) (k₂ := k₂) hw (by omega : t ≤ w) a
    have hvd := vbpUCoreVert_div_mod (L := w) (k₁ := k₁) (k₂ := k₂) hw (by omega : t + 1 ≤ w) b
    dsimp only [w] at *; rw [dite_eq_left_of_eq_true (eq_true ht)]; change (σ n (uEdgeVar N u v)).eval ι x = _
    dsimp only [σ]; rw [ite_true'' (hm ▸ hvC), hd, hm, hud.1, hud.2, hvd.1, hvd.2]; simp [PProjAtom.eval]
  exact ⟨⟨(immFamily_isVBPComplete R).2 _ hin, himm⟩, hin, fun P hP => ((immFamily_isVBPComplete R).2 P hP).trans himm⟩

/-! ### Part 4D: Remark 31 — `VF`-Completeness of Width-3 Homomorphism Families -/

open PNP.BenOrCleveFormulaToSL3Compiler

/-- Width-3 directed layered-grid pattern family `clv18VFDHFamily R` (`DH`, Remark 31). -/
def clv18VFDHFamily (R : Type) [CommRing R] : PolyFamily R :=
  dirHomPolyFamily R (fun n => vbpDG (n + 1)) (fun n => vbpDH 3 (n + 1))

/-- Width-3 injective directed pattern family `clv18VFIDHFamily R` (`IDH`, Remark 31). -/
def clv18VFIDHFamily (R : Type) [CommRing R] : PolyFamily R :=
  injDirHomPolyFamily R (fun n => vbpDG (n + 1)) (fun n => vbpDH 3 (n + 1))

/-- Width-3 spiked undirected pattern family `clv18VFIHFamily R k₁ k₂` (`IH`, Remark 31). -/
def clv18VFIHFamily (R : Type) [CommRing R] (k₁ k₂ : Nat) : PolyFamily R :=
  injHomPolyFamily R (fun n => vbpUG (n + 1) k₁ k₂) (fun n => vbpUH 3 (n + 1) k₁ k₂)

/-- **`CLV18` Remark 31 Width-3 `DH = IDH` Identity:**
Over every commutative ring `[CommRing R]`, `clv18VFDHFamily R = clv18VFIDHFamily R`. -/
theorem clv18_vf_dh_eq_idh (R : Type) [CommRing R] : clv18VFDHFamily R = clv18VFIDHFamily R := by
  dsimp only [clv18VFDHFamily, clv18VFIDHFamily, dirHomPolyFamily, injDirHomPolyFamily]; congr 1
  funext S _ ι n y
  exact dirHomPoly_eq_injDirHomPoly S _ _ (fun φ h => (vbpD_rigidity (by omega) (Nat.succ_pos n) φ h).2) y

private def pProjToArithCirc {R : Type} {N : Nat} : PProjAtom R N → ArithCirc R N
  | .const c => .const c | .var i => .var i
private abbrev CircMat3 (R : Type) (N : Nat) : Type := Fin 3 → Fin 3 → ArithCirc R N
private def circMat3Mul {R : Type} {N : Nat} (A B : CircMat3 R N) : CircMat3 R N := fun i j =>
  .add (.mul (A i 0) (B 0 j)) (.add (.mul (A i 1) (B 1 j)) (.mul (A i 2) (B 2 j)))
private def circMat3Tree {R : Type} {N : Nat} : Nat → (Nat → CircMat3 R N) → CircMat3 R N
  | 0, f => f 0
  | h + 1, f => circMat3Mul (circMat3Tree h f) (circMat3Tree h (fun i => f (i + 2 ^ h)))
private def matProdSeg {S : Type} [CommRing S] (M : Nat → Matrix (Fin 3) (Fin 3) S) : Nat → Matrix (Fin 3) (Fin 3) S
  | 0 => 1 | k + 1 => matProdSeg M k * M k
private theorem matProdSeg_add {S : Type} [CommRing S] (M : Nat → Matrix (Fin 3) (Fin 3) S) (m : Nat) :
    ∀ k, matProdSeg M (m + k) = matProdSeg M m * matProdSeg (fun i => M (i + m)) k
  | 0 => by simp [matProdSeg]
  | k + 1 => by rw [← Nat.add_assoc, matProdSeg, matProdSeg_add M m k, matProdSeg, mul_assoc, Nat.add_comm k m]
private theorem matProdSeg_stable {S : Type} [CommRing S] (M : Nat → Matrix (Fin 3) (Fin 3) S) (L : Nat)
    (h1 : ∀ i, L ≤ i → M i = 1) : ∀ k, matProdSeg M (L + k) = matProdSeg M L
  | 0 => rfl | k + 1 => by rw [← Nat.add_assoc, matProdSeg, matProdSeg_stable M L h1 k, h1 _ (by omega), mul_one]
private theorem matProdSeg_eq_listOfFn {S : Type} [CommRing S] (M : Nat → Matrix (Fin 3) (Fin 3) S) :
    ∀ k, matProdSeg M k = (List.ofFn fun p : Fin k => M p.1).prod
  | 0 => rfl
  | k + 1 => by
      have hof : (List.ofFn fun p : Fin (k + 1) => M p.1) = (List.ofFn fun p : Fin k => M p.1) ++ [M k] :=
        List.ext_getElem (by simp) fun t ht _ => by
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]; split_ifs
          · rfl
          · have htk : t = k := by simp only [List.length_ofFn] at ht; omega
            subst htk; simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hof, List.prod_append, List.prod_singleton, matProdSeg, matProdSeg_eq_listOfFn M k]
private theorem circMat3Tree_eval {R S : Type} [CommRing R] [CommRing S] {N : Nat} (ι : R →+* S) (x : Fin N → S) :
    ∀ (h : Nat) (f : Nat → CircMat3 R N),
      (Matrix.of fun a b => (circMat3Tree h f a b).evalRing ι x) =
        matProdSeg (fun k => Matrix.of fun a b => (f k a b).evalRing ι x) (2 ^ h)
  | 0, f => by simp [circMat3Tree, matProdSeg]
  | h + 1, f => by
      rw [circMat3Tree, pow_succ, Nat.mul_two, matProdSeg_add]
      rw [← circMat3Tree_eval ι x h f, ← circMat3Tree_eval ι x h (fun i => f (i + 2 ^ h))]
      ext i j; simp only [Matrix.of_apply, circMat3Mul, ArithCirc.evalRing, Matrix.mul_apply, Fin.sum_univ_three]
      ring
private theorem circMat3Tree_size_le {R : Type} {N : Nat} : ∀ (h : Nat) (f : Nat → CircMat3 R N),
    (∀ k a b, (f k a b).size = 1) → ∀ a b, (circMat3Tree h f a b).size + 1 ≤ 2 * 6 ^ h
  | 0, _, hf, a, b => by simp [circMat3Tree, hf]
  | h + 1, f, hf, a, b => by
      have hL := circMat3Tree_size_le h f hf
      have hR := circMat3Tree_size_le h (fun i => f (i + 2 ^ h)) fun k => hf (k + 2 ^ h)
      have hm : (circMat3Mul (circMat3Tree h f) (circMat3Tree h (fun i => f (i + 2 ^ h))) a b).size + 1 ≤
          6 * (2 * 6 ^ h) := by
        simp only [circMat3Mul, ArithCirc.size]
        have := hL a 0; have := hL a 1; have := hL a 2; have := hR 0 b; have := hR 1 b; have := hR 2 b; omega
      exact hm.trans (le_of_eq (by ring))
private def gridDP3ToCirc {R : Type} [CommRing R] {N : Nat} (eAt : Nat → Fin 3 → Fin 3 → PProjAtom R N)
    (scaff : List (PProjAtom R N)) (L : Nat) : ArithCirc R N :=
  let scaffC := scaff.foldr (fun a acc => .mul (pProjToArithCirc a) acc) (.const 1)
  let seq : Nat → CircMat3 R N := fun k a b =>
    if k < L then pProjToArithCirc (eAt k a b) else if a = b then .const 1 else .const 0
  .mul scaffC (circMat3Tree (Nat.clog 2 L) seq 0 0)
private theorem gridDP3ToCirc_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (eAt : Nat → Fin 3 → Fin 3 → PProjAtom R N) (scaff : List (PProjAtom R N)) (L : Nat)
    (ι : R →+* S) (x : Fin N → S) :
    (gridDP3ToCirc eAt scaff L).size ≤ 2 * scaff.length + 2 * (2 * L + 1) ^ 3 + 2 ∧
    (gridDP3ToCirc eAt scaff L).evalRing ι x =
      (scaff.map (PProjAtom.eval ι x)).prod * gridDP 3 (fun t a b => (eAt t a b).eval ι x) L ⟨0, by omega⟩ := by
  let scaffC := scaff.foldr (fun a acc => ArithCirc.mul (pProjToArithCirc a) acc) (.const 1)
  let seq : Nat → CircMat3 R N := fun k a b =>
    if k < L then pProjToArithCirc (eAt k a b) else if a = b then .const 1 else .const 0
  have hfold : ∀ l : List (PProjAtom R N),
      (l.foldr (fun a acc => ArithCirc.mul (pProjToArithCirc a) acc) (.const 1)).size ≤ 2 * l.length + 1 ∧
      (l.foldr (fun a acc => ArithCirc.mul (pProjToArithCirc a) acc) (.const 1)).evalRing ι x =
        (l.map (PProjAtom.eval ι x)).prod := fun l => by
    induction l with | nil => simp [ArithCirc.size, ArithCirc.evalRing] | cons a as ih =>
      have h1 : (pProjToArithCirc a).size = 1 := by cases a <;> rfl
      have h2 : (pProjToArithCirc a).evalRing ι x = a.eval ι x := by cases a <;> rfl
      simp only [List.foldr_cons, ArithCirc.size, List.length_cons, List.map_cons, List.prod_cons] at ih ⊢
      exact ⟨by omega, by simp [ArithCirc.evalRing, h2, ih.2]⟩
  have hsc_sz : scaffC.size ≤ 2 * scaff.length + 1 := (hfold scaff).1
  have hf1 : ∀ k a b, (seq k a b).size = 1 := fun k a b => by
    dsimp only [seq]; by_cases hk : k < L
    · simp only [hk, ↓reduceIte]; cases eAt k a b <;> rfl
    · simp only [hk, ↓reduceIte]; split_ifs <;> rfl
  have hg_sz : (circMat3Tree (Nat.clog 2 L) seq 0 0).size + 1 ≤ 2 * (2 * L + 1) ^ 3 := by
    refine (circMat3Tree_size_le _ _ hf1 0 0).trans (Nat.mul_le_mul_left 2 ?_)
    have h6 : 6 ^ Nat.clog 2 L ≤ (2 ^ Nat.clog 2 L) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    exact h6.trans (Nat.pow_le_pow_left (two_pow_clog_le L) 3)
  refine ⟨by dsimp [gridDP3ToCirc, ArithCirc.size]; dsimp only [scaffC, seq] at hsc_sz hg_sz; omega, ?_⟩
  dsimp only [gridDP3ToCirc, ArithCirc.evalRing]; rw [(hfold scaff).2]; congr 1
  have hcm := congrFun (congrFun (circMat3Tree_eval ι x (Nat.clog 2 L) seq) 0) 0
  dsimp only [Matrix.of_apply] at hcm; rw [hcm]
  have hle : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by decide) L
  have hst := matProdSeg_stable (fun k => Matrix.of fun a b => (seq k a b).evalRing ι x) L (fun k hk => by
    ext a b; simp only [Matrix.of_apply, seq, ite_false'' (by omega : ¬ k < L), Matrix.one_apply]
    split_ifs <;> simp [ArithCirc.evalRing]) (2 ^ Nat.clog 2 L - L)
  rw [Nat.add_sub_cancel' hle] at hst
  rw [hst, matProdSeg_eq_listOfFn, gridDP_eq_matProd 3 (by omega) _ L ⟨0, by omega⟩]
  refine congrArg (fun M : Matrix _ _ _ => M 0 0) (congrArg List.prod (congrArg List.ofFn (funext fun p => ?_)))
  ext a b; dsimp only [Matrix.of_apply, seq]; rw [ite_true'' p.isLt]; cases eAt p.1 a b <;> rfl
private def algFormulaMap {R S var : Type} [CommRing R] [CommRing S] (ι : R →+* S) :
    AlgFormula R var → AlgFormula S var
  | .const c => .const (ι c) | .var i => .var i | .neg f => .neg (algFormulaMap ι f)
  | .add f g => .add (algFormulaMap ι f) (algFormulaMap ι g) | .mul f g => .mul (algFormulaMap ι f) (algFormulaMap ι g)
private theorem algFormulaMap_eval {R S var : Type} [CommRing R] [CommRing S] (ι : R →+* S) (x : var → S) :
    ∀ F : AlgFormula R var, (algFormulaMap ι F).eval x = match F with
      | .const c => ι c | .var i => x i | .neg f => -(algFormulaMap ι f).eval x
      | .add f g => (algFormulaMap ι f).eval x + (algFormulaMap ι g).eval x
      | .mul f g => (algFormulaMap ι f).eval x * (algFormulaMap ι g).eval x
  | .const _ | .var _ | .neg _ | .add _ _ | .mul _ _ => rfl
private def mapCoef {R S var : Type} [CommRing R] [CommRing S] (ι : R →+* S) : Coef R var → Coef S var
  | .const c => .const (ι c) | .var k => .var k | .negVar k => .negVar k
private def mapInstr {R S var : Type} [CommRing R] [CommRing S] (ι : R →+* S) (I : Instr R var 3) :
    Instr S var 3 := ⟨I.dst, I.src, I.ne, mapCoef ι I.coef⟩
private theorem compile_mapAlgFormula {R S var : Type} [CommRing R] [CommRing S] (ι : R →+* S) :
    ∀ (F : AlgFormula R var) (i j : Fin 3) (h : i ≠ j) (s : Bool),
      (compile F i j h s).map (mapInstr ι) = compile (algFormulaMap ι F) i j h s
  | .const c, i, j, h, s => by cases s <;> simp [compile, algFormulaMap, mapInstr, mapCoef, signed]
  | .var v, _, _, _, s => by cases s <;> simp [compile, algFormulaMap, mapInstr, mapCoef]
  | .neg F, i, j, h, s => compile_mapAlgFormula ι F i j h (!s)
  | .add F G, i, j, h, s => by
      simp [compile, algFormulaMap, List.map_append, compile_mapAlgFormula ι F, compile_mapAlgFormula ι G]
  | .mul F G, i, j, h, s => by
      simp [compile, algFormulaMap, List.map_append, compile_mapAlgFormula ι F, compile_mapAlgFormula ι G]
private def evalMat {R S : Type} [CommRing R] [CommRing S] {N : Nat} (ι : R →+* S) (x : Fin N → S)
    (M : Fin 3 → Fin 3 → PProjAtom R N) : Matrix (Fin 3) (Fin 3) S := Matrix.of fun a b => (M a b).eval ι x
private def tvAtom {R : Type} [CommRing R] {N : Nat} (i j : Fin 3) (c : PProjAtom R N) :
    Fin 3 → Fin 3 → PProjAtom R N :=
  fun a b => if a = i ∧ b = j then c else if a = b then .const 1 else .const 0
private def diagNeg {R : Type} [CommRing R] {N : Nat} (d : Fin 3) : Fin 3 → Fin 3 → PProjAtom R N :=
  fun a b => if a = b then if a = d then .const (-1) else .const 1 else .const 0
private def selRow2 {R : Type} [CommRing R] {N : Nat} : Fin 3 → Fin 3 → PProjAtom R N :=
  fun a b => if a = 0 ∧ b = 2 then .const 1 else .const 0
private def instrAtomMats {R : Type} [CommRing R] {N : Nat} (I : Instr R (Fin N) 3) :
    List (Fin 3 → Fin 3 → PProjAtom R N) := match I.coef with
  | .const c => [tvAtom I.dst I.src (.const c)] | .var k => [tvAtom I.dst I.src (.var k)]
  | .negVar k => [diagNeg I.dst, tvAtom I.dst I.src (.var k), diagNeg I.dst]
private theorem instrAtomMats_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (I : Instr R (Fin N) 3) :
    (instrAtomMats I).length ≤ 3 ∧
    ((instrAtomMats I).map (evalMat ι x)).prod = instrMatrix (mapInstr ι I) x := by
  have htv : ∀ c : PProjAtom R N, evalMat ι x (tvAtom I.dst I.src c) = tv I.dst I.src (c.eval ι x) := fun c => by
    ext a b; dsimp only [evalMat, Matrix.of_apply, tvAtom]; rw [tv_apply]
    by_cases h1 : a = I.dst ∧ b = I.src
    · have hne : a ≠ b := fun h => I.ne (h1.1.symm.trans (h.trans h1.2))
      rw [ite_true'' h1, ite_true'' (⟨h1.1.symm, h1.2.symm⟩ : I.dst = a ∧ I.src = b), ite_false'' hne, zero_add]
    · rw [ite_false'' h1, ite_false'' (fun h => h1 ⟨h.1.symm, h.2.symm⟩ : ¬ (I.dst = a ∧ I.src = b))]
      by_cases hab : a = b <;> simp [hab, PProjAtom.eval]
  cases hc : I.coef with
  | const c => simp [instrAtomMats, hc, htv, instrMatrix, mapInstr, mapCoef, Coef.eval, PProjAtom.eval]
  | var k => simp [instrAtomMats, hc, htv, instrMatrix, mapInstr, mapCoef, Coef.eval, PProjAtom.eval]
  | negVar k =>
      refine ⟨by simp [instrAtomMats, hc], ?_⟩
      simp only [instrAtomMats, hc, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, htv,
        PProjAtom.eval, instrMatrix, mapInstr, mapCoef, Coef.eval]
      let sg : Fin 3 → S := fun t => if t = I.dst then -1 else 1
      have hdiag : ∀ r c : Fin 3, evalMat ι x (diagNeg I.dst) r c = if r = c then sg r else 0 := fun r c => by
        dsimp only [evalMat, Matrix.of_apply, diagNeg, sg]; by_cases hrc : r = c
        · subst hrc; by_cases hrd : r = I.dst <;> simp [hrd, PProjAtom.eval]
        · simp [hrc, PProjAtom.eval]
      have hd : ∀ M : Matrix (Fin 3) (Fin 3) S, evalMat ι x (diagNeg I.dst) * (M * evalMat ι x (diagNeg I.dst)) =
          Matrix.of fun a b => sg a * M a b * sg b := fun M => by
        ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_three, hdiag, Matrix.of_apply]
        fin_cases a <;> fin_cases b <;> simp <;> ring
      rw [hd]; ext a b; simp only [Matrix.of_apply, tv_apply, sg]; by_cases hab : a = b
      · subst hab; have h0 : ¬ (I.dst = a ∧ I.src = a) := fun h => I.ne (h.1.trans h.2.symm)
        simp [h0]; split_ifs <;> ring
      · by_cases ha : a = I.dst
        · subst ha; simp [hab, Ne.symm hab]
        · simp [hab, ha, Ne.symm ha]
private theorem slpAtomMats_spec {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (P : ThreeRegSLP R (Fin N)) :
    (P.reverse.flatMap instrAtomMats).length ≤ 3 * P.length ∧
    ((P.reverse.flatMap instrAtomMats).map (evalMat ι x)).prod = slpMatrix (P.map (mapInstr ι)) x := by
  have hlen : ∀ Q : ThreeRegSLP R (Fin N), (Q.flatMap instrAtomMats).length ≤ 3 * Q.length := fun Q => by
    induction Q with | nil => simp | cons I Q ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := (instrAtomMats_spec ι x I).1; omega
  refine ⟨(hlen P.reverse).trans (by rw [List.length_reverse]), ?_⟩
  induction P with
  | nil => simp
  | cons I P ih =>
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.prod_append, ih, List.map_cons, slpMatrix_cons, (instrAtomMats_spec ι x I).2]
private def optAddCirc {R : Type} {N : Nat} : Option (ArithCirc R N) → ArithCirc R N → ArithCirc R N
  | none, b => b | some a, b => .add a b
private def optMul1 {R : Type} {N : Nat} : Option (ArithCirc R N) → ArithCirc R N → ArithCirc R N
  | none, b => b | some a, b => .mul a b
private def optMulCirc {R : Type} {N : Nat} : Option (ArithCirc R N) → ArithCirc R N → Option (ArithCirc R N)
  | none, _ => none | some a, b => some (.mul a b)
private def optSize {R : Type} {N : Nat} : Option (ArithCirc R N) → Nat | none => 0 | some c => c.size
private def optEvalMul {R S : Type} [CommRing R] [CommRing S] {N : Nat} (A : Option (ArithCirc R N))
    (ι : R →+* S) (x : Fin N → S) (v : S) : S := A.elim v (fun a => a.evalRing ι x * v)
private def optEvalAdd {R S : Type} [CommRing R] [CommRing S] {N : Nat} (B : Option (ArithCirc R N))
    (ι : R →+* S) (x : Fin N → S) (v : S) : S := B.elim v (fun b => v + b.evalRing ι x)
private def splitCent {R : Type} {N : Nat} (lim : Nat) :
    ArithCirc R N → ArithCirc R N × Option (ArithCirc R N) × Option (ArithCirc R N)
  | .const c => (.const c, none, none) | .var i => (.var i, none, none)
  | .add a b => if lim < a.size then let r := splitCent lim a; (r.1, r.2.1, some (optAddCirc r.2.2 b))
      else if lim < b.size then let r := splitCent lim b; (r.1, r.2.1, some (optAddCirc r.2.2 a))
      else (.add a b, none, none)
  | .mul a b => if lim < a.size then let r := splitCent lim a; (r.1, some (optMul1 r.2.1 b), optMulCirc r.2.2 b)
      else if lim < b.size then let r := splitCent lim b; (r.1, some (optMul1 r.2.1 a), optMulCirc r.2.2 a)
      else (.mul a b, none, none)
private theorem splitCent_spec {R : Type} [CommRing R] {N : Nat} (lim : Nat) (hlim : 1 ≤ lim) :
    ∀ C : ArithCirc R N, lim < C.size → let r := splitCent lim C
      lim < r.1.size ∧ (∃ T1 T2, (r.1 = .add T1 T2 ∨ r.1 = .mul T1 T2) ∧ T1.size ≤ lim ∧ T2.size ≤ lim) ∧
      optSize r.2.1 + r.1.size ≤ C.size ∧ optSize r.2.2 + r.1.size ≤ C.size ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        C.evalRing ι x = optEvalAdd r.2.2 ι x (optEvalMul r.2.1 ι x (r.1.evalRing ι x))
  | .const _, h => by simp [ArithCirc.size] at h; omega
  | .var _, h => by simp [ArithCirc.size] at h; omega
  | .add a b, h => by
      dsimp only [splitCent]; split_ifs with ha hb
      · obtain ⟨h1, h2, h3, h4, h5⟩ := splitCent_spec lim hlim a ha; refine ⟨h1, h2, ?_, ?_, ?_⟩
        · dsimp only [ArithCirc.size]; omega
        · cases hB : (splitCent lim a).2.2 <;> simp [optSize, optAddCirc, ArithCirc.size, hB] at h4 ⊢ <;> omega
        · intro S _ ι x; rw [ArithCirc.evalRing, h5 ι x]
          cases (splitCent lim a).2.2 <;> simp [optEvalAdd, optAddCirc, ArithCirc.evalRing]; ring
      · obtain ⟨h1, h2, h3, h4, h5⟩ := splitCent_spec lim hlim b hb; refine ⟨h1, h2, ?_, ?_, ?_⟩
        · dsimp only [ArithCirc.size]; omega
        · cases hB : (splitCent lim b).2.2 <;> simp [optSize, optAddCirc, ArithCirc.size, hB] at h4 ⊢ <;> omega
        · intro S _ ι x; rw [ArithCirc.evalRing, h5 ι x]
          cases (splitCent lim b).2.2 <;> simp [optEvalAdd, optAddCirc, ArithCirc.evalRing] <;> ring
      · exact ⟨h, ⟨a, b, Or.inl rfl, Nat.not_lt.mp ha, Nat.not_lt.mp hb⟩, by simp [optSize], by simp [optSize],
          fun ι x => rfl⟩
  | .mul a b, h => by
      dsimp only [splitCent]; split_ifs with ha hb
      · obtain ⟨h1, h2, h3, h4, h5⟩ := splitCent_spec lim hlim a ha; refine ⟨h1, h2, ?_, ?_, ?_⟩
        · cases hA : (splitCent lim a).2.1 <;> simp [optSize, optMul1, ArithCirc.size, hA] at h3 ⊢ <;> omega
        · cases hB : (splitCent lim a).2.2 <;> simp [optSize, optMulCirc, ArithCirc.size, hB] at h4 ⊢ <;> omega
        · intro S _ ι x; rw [ArithCirc.evalRing, h5 ι x]
          cases (splitCent lim a).2.1 <;> cases (splitCent lim a).2.2 <;>
            simp [optEvalAdd, optEvalMul, optMul1, optMulCirc, ArithCirc.evalRing] <;> ring
      · obtain ⟨h1, h2, h3, h4, h5⟩ := splitCent_spec lim hlim b hb; refine ⟨h1, h2, ?_, ?_, ?_⟩
        · cases hA : (splitCent lim b).2.1 <;> simp [optSize, optMul1, ArithCirc.size, hA] at h3 ⊢ <;> omega
        · cases hB : (splitCent lim b).2.2 <;> simp [optSize, optMulCirc, ArithCirc.size, hB] at h4 ⊢ <;> omega
        · intro S _ ι x; rw [ArithCirc.evalRing, h5 ι x]
          cases (splitCent lim b).2.1 <;> cases (splitCent lim b).2.2 <;>
            simp [optEvalAdd, optEvalMul, optMul1, optMulCirc, ArithCirc.evalRing] <;> ring
      · exact ⟨h, ⟨a, b, Or.inr rfl, Nat.not_lt.mp ha, Nat.not_lt.mp hb⟩, by simp [optSize], by simp [optSize],
          fun ι x => rfl⟩
private def brentBalance {R : Type} {N : Nat} : Nat → ArithCirc R N → AlgFormula R (Fin N)
  | 0, .const c => .const c | 0, .var i => .var i
  | 0, .add a b => .add (brentBalance 0 a) (brentBalance 0 b)
  | 0, .mul a b => .mul (brentBalance 0 a) (brentBalance 0 b)
  | h + 1, C => if C.size ≤ 1 then brentBalance 0 C else
      let r := splitCent (C.size / 2) C
      let ft := match r.1 with
        | .add T1 T2 => AlgFormula.add (brentBalance h T1) (brentBalance h T2)
        | .mul T1 T2 => AlgFormula.mul (brentBalance h T1) (brentBalance h T2)
        | .const c => .const c | .var i => .var i
      let fm := match r.2.1 with | none => ft | some A => .mul (brentBalance h A) ft
      match r.2.2 with | none => fm | some B => .add fm (brentBalance h B)
private theorem brentBalance_spec {R : Type} [CommRing R] {N : Nat} : ∀ (h : Nat) (C : ArithCirc R N),
    C.size ≤ 2 ^ h → (brentBalance h C).depth ≤ 3 * h ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
        (algFormulaMap ι (brentBalance h C)).eval x = C.evalRing ι x
  | 0, C, hC => by
      cases C with
      | const c => exact ⟨by simp [brentBalance, AlgFormula.depth], fun ι x => by
          simp [brentBalance, algFormulaMap, AlgFormula.eval, ArithCirc.evalRing]⟩
      | var i => exact ⟨by simp [brentBalance, AlgFormula.depth], fun ι x => by
          simp [brentBalance, algFormulaMap, AlgFormula.eval, ArithCirc.evalRing]⟩
      | add a b => have ha := a.size_pos; have hb := b.size_pos; simp [ArithCirc.size] at hC; omega
      | mul a b => have ha := a.size_pos; have hb := b.size_pos; simp [ArithCirc.size] at hC; omega
  | h + 1, C, hC => by
      unfold brentBalance; split_ifs with h1
      · obtain ⟨hd, hev⟩ := brentBalance_spec 0 C h1
        exact ⟨hd.trans (by omega), hev⟩
      · have hlim1 : 1 ≤ C.size / 2 := by omega
        have hlim2 : C.size / 2 < C.size := by omega
        obtain ⟨hgt, ⟨T1, T2, hT, hT1, hT2⟩, hA_le, hB_le, hev⟩ := splitCent_spec (C.size / 2) hlim1 C hlim2
        have hhalf : C.size / 2 ≤ 2 ^ h := by rw [pow_succ'] at hC; omega
        obtain ⟨hd1, he1⟩ := brentBalance_spec h T1 (hT1.trans hhalf)
        obtain ⟨hd2, he2⟩ := brentBalance_spec h T2 (hT2.trans hhalf)
        set r := splitCent (C.size / 2) C
        let ft := match r.1 with
          | .add T1 T2 => AlgFormula.add (brentBalance h T1) (brentBalance h T2)
          | .mul T1 T2 => AlgFormula.mul (brentBalance h T1) (brentBalance h T2)
          | .const c => .const c | .var i => .var i
        let fm := match r.2.1 with | none => ft | some A => .mul (brentBalance h A) ft
        have hft : ft.depth ≤ 3 * h + 1 ∧ ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
            (algFormulaMap ι ft).eval x = r.1.evalRing ι x := by
          rcases hT with hT_add | hT_mul <;> [change r.1 = _ at hT_add; change r.1 = _ at hT_mul]
          · dsimp only [ft]; rw [hT_add]; refine ⟨by simp [AlgFormula.depth]; omega, fun ι x => ?_⟩
            simp [algFormulaMap_eval, he1, he2, ArithCirc.evalRing]
          · dsimp only [ft]; rw [hT_mul]; refine ⟨by simp [AlgFormula.depth]; omega, fun ι x => ?_⟩
            simp [algFormulaMap_eval, he1, he2, ArithCirc.evalRing]
        have hfm : fm.depth ≤ 3 * h + 2 ∧ ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
            (algFormulaMap ι fm).eval x = optEvalMul r.2.1 ι x (r.1.evalRing ι x) := by
          cases hA : r.2.1 with
          | none => exact ⟨by dsimp [fm]; rw [hA]; dsimp only; omega, fun ι x => by simp [fm, hA, optEvalMul, hft.2]⟩
          | some A =>
              have hAsz : A.size ≤ 2 ^ h := by
                change optSize r.2.1 + r.1.size ≤ C.size at hA_le; rw [hA] at hA_le
                simp only [optSize] at hA_le; omega
              obtain ⟨hdA, heA⟩ := brentBalance_spec h A hAsz
              refine ⟨by dsimp [fm]; rw [hA]; simp [AlgFormula.depth]; omega, fun ι x => ?_⟩
              dsimp only [fm]; rw [hA]; simp [algFormulaMap_eval, optEvalMul, heA ι x, hft.2 ι x]
        change (match r.2.2 with | none => fm | some B => .add fm (brentBalance h B)).depth ≤ 3 * (h + 1) ∧
          ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin N → S),
            (algFormulaMap ι (match r.2.2 with | none => fm | some B => .add fm (brentBalance h B))).eval x =
              C.evalRing ι x
        cases hB : r.2.2 with
        | none => exact ⟨by dsimp; omega, fun ι x => by rw [hev ι x]; simp [optEvalAdd, hfm.2 ι x, hB]⟩
        | some B =>
            have hBsz : B.size ≤ 2 ^ h := by
              change optSize r.2.2 + r.1.size ≤ C.size at hB_le; rw [hB] at hB_le
              simp only [optSize] at hB_le; omega
            obtain ⟨hdB, heB⟩ := brentBalance_spec h B hBsz
            exact ⟨by simp [AlgFormula.depth]; omega, fun ι x => by
              rw [hev ι x]; simp [algFormulaMap_eval, optEvalAdd, hfm.2 ι x, heB ι x, hB]⟩
private theorem vf_to_width3_mats {R : Type} [CommRing R] {P : PolyFamily R} (hP : InVF R P) :
    ∃ (m : Nat → Nat) (mats : (n : Nat) → List (Fin 3 → Fin 3 → PProjAtom R (P.numVars n))),
      IsPolyBounded m ∧ (∀ n, (mats n).length = m n + 1) ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
        ((mats n).map (evalMat ι x)).prod 0 0 = P.evalHom ι n x := by
  obtain ⟨_, F, cs, ks, hsz, hev⟩ := hP
  let prog (n : Nat) := compile (brentBalance (Nat.clog 2 (F n).size) (F n)) 2 0 two_ne_zero_fin3 true
  let rest (n : Nat) := (prog n).reverse.flatMap instrAtomMats
  refine ⟨fun n => (rest n).length, fun n => selRow2 :: rest n, ?_, fun _ => rfl, fun {S} _ ι n x => ?_⟩
  · refine ⟨3 * (2 * cs + 1) ^ 6, 6 * ks, fun n => ?_⟩
    have hp := (slpAtomMats_spec (RingHom.id R) (fun _ => 0) (prog n)).1
    have hcl := compileFormula_length_le_four_pow_depth
      (brentBalance (Nat.clog 2 (F n).size) (F n)) 2 0 two_ne_zero_fin3 true
    have hbd := (brentBalance_spec (Nat.clog 2 (F n).size) (F n) (Nat.le_pow_clog (by decide) _)).1
    have h4 : (prog n).length ≤ (2 * (F n).size + 1) ^ 6 := by
      refine hcl.trans ((Nat.pow_le_pow_right (by decide) hbd).trans ?_)
      have hpow : 4 ^ (3 * Nat.clog 2 (F n).size) = (2 ^ Nat.clog 2 (F n).size) ^ 6 := by
        rw [show (4 : Nat) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
      exact hpow ▸ Nat.pow_le_pow_left (two_pow_clog_le _) 6
    have h1 : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow _ _ (by omega)
    have hFs : 2 * (F n).size + 1 ≤ (2 * cs + 1) * (n + 2) ^ ks := by have := hsz n; nlinarith
    have hm := (Nat.mul_le_mul_left 3 (h4.trans (Nat.pow_le_pow_left hFs 6))).trans_eq (by
      rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm ks 6, ← mul_assoc])
    exact hp.trans hm
  · rw [List.map_cons, List.prod_cons, (slpAtomMats_spec ι x (prog n)).2, compile_mapAlgFormula,
      (compileFormula_correct _ 2 0 two_ne_zero_fin3 x).1, Matrix.mul_apply, Fin.sum_univ_three]
    simp [evalMat, selRow2, PProjAtom.eval, tv_apply]
    exact ((brentBalance_spec (Nat.clog 2 (F n).size) (F n) (Nat.le_pow_clog (by decide) _)).2 ι x).trans (hev ι n x)
/-- **`CLV18` Remark 31 (`VF`-Completeness of Width-3 `IH`, `DH`, and `IDH` Homomorphisms):**
Over `[CommRing R]`, `clv18VFDHFamily R = clv18VFIDHFamily R`, and all three width-3 families are `IsVFComplete R`. -/
theorem clv18_remark31_vf_complete_ih_dh_idh (R : Type) [CommRing R] {k₁ k₂ : Nat}
    (hk1_3 : 3 ≤ k₁) (hk1_odd : k₁ % 2 = 1) (hk2_3 : 3 ≤ k₂) (hk2_odd : k₂ % 2 = 1) (hk_ne : k₁ ≠ k₂) :
    clv18VFDHFamily R = clv18VFIDHFamily R ∧ IsVFComplete R (clv18VFDHFamily R) ∧
    IsVFComplete R (clv18VFIDHFamily R) ∧ IsVFComplete R (clv18VFIHFamily R k₁ k₂) := by
  have heq := clv18_vf_dh_eq_idh R; have hin_dh : InVF R (clv18VFDHFamily R) := by
    let eAt (n t : Nat) (a b : Fin 3) : PProjAtom R ((vbpDH 3 (n + 1)).numV * (vbpDH 3 (n + 1)).numV) :=
      if _ : t < n + 1 then .var (dEdgeVar (vbpDH 3 (n + 1)).numV
        (vbpDVert (by omega) t a) (vbpDVert (by omega) (t + 1) b)) else .const 0
    refine ⟨⟨144, 2, fun n => by
        dsimp only [clv18VFDHFamily, dirHomPolyFamily, vbpDH, mkDGraphFromAdj, mkDGraph]; nlinarith⟩,
      fun n => gridDP3ToCirc (eAt n) [] (n + 1), 60, 3, fun n => by
        dsimp only; have h := (gridDP3ToCirc_spec (eAt n) [] (n + 1) (RingHom.id R) (fun _ => 0)).1
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
        have hcb : 2 * (2 * (n + 1) + 1) ^ 3 ≤ 16 * (n + 2) ^ 3 := by
          have := Nat.pow_le_pow_left (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 2)) 3
          nlinarith [show (2 * (n + 2)) ^ 3 = 8 * (n + 2) ^ 3 by ring]
        have h1 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
        exact h.trans (by omega),
      fun {S} _ ι n y => by
        let y' : Fin ((vbpDH 3 (n + 1)).numV * (vbpDH 3 (n + 1)).numV) → S := y
        have h := (gridDP3ToCirc_spec (eAt n) [] (n + 1) ι y').2; simp only [List.map_nil, List.prod_nil, one_mul] at h
        change (gridDP3ToCirc (eAt n) [] (n + 1)).evalRing ι y' = dirHomPoly S (vbpDG (n + 1)) (vbpDH 3 (n + 1)) y'
        rw [h, vbpD_eval_eq_gridDP (by omega) (by omega : 0 < n + 1) y']
        exact gridDP_congr 3 _ _ (n + 1) (fun t ht a b => by simp only [eAt, ht, ↓reduceDIte, PProjAtom.eval]) _⟩
  have hhard_dh : IsVFHard R (clv18VFDHFamily R) := fun P hP => by
    obtain ⟨m, mats, hm, hlen, hev⟩ := vf_to_width3_mats hP
    let σ : (n : Nat) → Fin ((vbpDH 3 (m n + 1)).numV * (vbpDH 3 (m n + 1)).numV) → PProjAtom R (P.numVars n) :=
      fun n idx => let L := m n + 1; let N := (L + 1) * 3; let u0 := idx.1 / N; let v0 := idx.1 % N
        if v0 / 3 = u0 / 3 + 1 then ((mats n).getD (u0 / 3) (fun _ _ => .const 0))
          ⟨u0 % 3, Nat.mod_lt _ (by omega)⟩ ⟨v0 % 3, Nat.mod_lt _ (by omega)⟩ else .const 0
    refine ⟨m, σ, hm, fun {S} _ ι n x => ?_⟩
    change dirHomPoly S (vbpDG (m n + 1)) (vbpDH 3 (m n + 1)) (fun j => (σ n j).eval ι x) = P.evalHom ι n x
    rw [vbpD_eval_eq_gridDP (by omega) (by omega : 0 < m n + 1) (fun j => (σ n j).eval ι x),
      gridDP_eq_matProd 3 (by omega) _ (m n + 1) ⟨0, by omega⟩, ← hev ι n x]
    apply congrArg (fun M : Matrix (Fin 3) (Fin 3) S => M 0 0); apply congrArg List.prod
    apply List.ext_getElem; · simp [hlen n]
    · intro t ht _; simp only [List.length_ofFn] at ht; ext a b
      simp only [List.getElem_ofFn, List.getElem_map, Matrix.of_apply]
      have hu := vbpDVert_div_mod (L := m n + 1) (by omega : 0 < 3) (t := t) (by omega) a
      have hv := vbpDVert_div_mod (L := m n + 1) (by omega : 0 < 3) (t := t + 1) (by omega) b
      obtain ⟨hd, hm'⟩ := dEdgeVar_div_mod (vbpDVert (L := m n + 1) (by omega) t a)
        (vbpDVert (L := m n + 1) (by omega) (t + 1) b)
      simp only [ht, ↓reduceDIte]; change (σ n _).eval ι x = _; dsimp only [σ, vbpDH, mkDGraphFromAdj, mkDGraph]
      rw [hd, hm', hu.1, hv.1, ite_true'' rfl]
      simp only [List.getD_eq_getElem?_getD, hlen n, ht, List.getElem?_eq_getElem, Option.getD_some,
        evalMat, Matrix.of_apply]
      exact congrArg (PProjAtom.eval ι x)
        (congr (congrArg (GetElem.getElem (mats n) t (hlen n ▸ ht)) (Fin.ext hu.2)) (Fin.ext hv.2))
  have hin_ih : InVF R (clv18VFIHFamily R k₁ k₂) := by
    let eAt (n t : Nat) (a b : Fin 3) : PProjAtom R (vbpUNumV 3 (n + 1) k₁ k₂ * vbpUNumV 3 (n + 1) k₁ k₂) :=
      if _ : t < n + 1 then .var (uEdgeVar (vbpUNumV 3 (n + 1) k₁ k₂)
        (vbpUCoreVert 3 (n + 1) k₁ k₂ t a) (vbpUCoreVert 3 (n + 1) k₁ k₂ (t + 1) b)) else .const 0
    let pref (n : Nat) := (vbpUScaffPairs 3 (n + 1) k₁ k₂).map fun e =>
      PProjAtom.var (R := R) (uEdgeVar (vbpUNumV 3 (n + 1) k₁ k₂) e.1 e.2)
    have hplen : ∀ n, (pref n).length = k₁ + k₂ + 2 := fun n => by
      dsimp only [pref, vbpUScaffPairs]; simp only [Nat.succ_pos, hk1_3, hk2_3, and_self, ↓reduceDIte,
        List.length_append, List.length_cons, List.length_map, List.length_finRange]; omega
    refine ⟨⟨(k₁ + k₂ + 3) ^ 2, 2, fun n => by
        change vbpUNumV 3 (n + 1) k₁ k₂ * vbpUNumV 3 (n + 1) k₁ k₂ ≤ _
        have hk : k₁ + k₂ ≤ (k₁ + k₂) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
        have hN : vbpUNumV 3 (n + 1) k₁ k₂ ≤ (k₁ + k₂ + 3) * (n + 2) := by dsimp [vbpUNumV]; nlinarith
        exact (Nat.mul_le_mul hN hN).trans_eq (by ring)⟩,
      fun n => gridDP3ToCirc (eAt n) (pref n) (n + 1), 2 * (k₁ + k₂) + 65, 3, fun n => by
        dsimp only; have h := (gridDP3ToCirc_spec (eAt n) (pref n) (n + 1) (RingHom.id R) (fun _ => 0)).1
        rw [hplen n] at h; have hcb : 2 * (2 * (n + 1) + 1) ^ 3 ≤ 16 * (n + 2) ^ 3 := by
          have := Nat.pow_le_pow_left (by omega : 2 * (n + 1) + 1 ≤ 2 * (n + 2)) 3
          nlinarith [show (2 * (n + 2)) ^ 3 = 8 * (n + 2) ^ 3 by ring]
        have h1 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
        have h2 : 8 ≤ (n + 2) ^ 3 := by nlinarith [sq (n + 2)]
        have hk : 2 * (k₁ + k₂) ≤ 2 * (k₁ + k₂) * (n + 2) ^ 3 := Nat.le_mul_of_pos_right _ h1
        exact h.trans (by linarith [hcb, h1, h2, hk, show (2 * (k₁ + k₂) + 65) * (n + 2) ^ 3 =
          2 * (k₁ + k₂) * (n + 2) ^ 3 + 65 * (n + 2) ^ 3 by ring]),
      fun {S} _ ι n y => by
        let y' : Fin (vbpUNumV 3 (n + 1) k₁ k₂ * vbpUNumV 3 (n + 1) k₁ k₂) → S := y
        have h := (gridDP3ToCirc_spec (eAt n) (pref n) (n + 1) ι y').2
        rw [(by dsimp only [pref, vbpUScaffProd]; rw [List.map_map]; rfl :
          ((pref n).map (PProjAtom.eval ι y')).prod = vbpUScaffProd S 3 (n + 1) k₁ k₂ y')] at h
        change (gridDP3ToCirc (eAt n) (pref n) (n + 1)).evalRing ι y' =
          injHomPoly S (vbpUG (n + 1) k₁ k₂) (vbpUH 3 (n + 1) k₁ k₂) y'
        rw [h, vbpU_eval_eq_gridDP (by omega) (by omega : 0 < n + 1) hk1_3 hk1_odd hk2_3 hk2_odd hk_ne y']
        exact congrArg (vbpUScaffProd S 3 (n + 1) k₁ k₂ y' * ·)
          (gridDP_congr 3 _ _ (n + 1) (fun t ht a b => by simp only [eAt, ht, ↓reduceDIte, PProjAtom.eval]) _)⟩
  have hhard_ih : IsVFHard R (clv18VFIHFamily R k₁ k₂) := fun P hP => by
    obtain ⟨m, mats, hm, hlen, hev⟩ := vf_to_width3_mats hP
    let σ : (n : Nat) → Fin ((vbpUH 3 (m n + 1) k₁ k₂).numV * (vbpUH 3 (m n + 1) k₁ k₂).numV) →
        PProjAtom R (P.numVars n) := fun n idx =>
      let L := m n + 1; let N := vbpUNumV 3 L k₁ k₂; let C := (L + 1) * 3; let u0 := idx.1 / N; let v0 := idx.1 % N
      if v0 < C then if v0 / 3 = u0 / 3 + 1 then ((mats n).getD (u0 / 3) (fun _ _ => .const 0))
        ⟨u0 % 3, Nat.mod_lt _ (by omega)⟩ ⟨v0 % 3, Nat.mod_lt _ (by omega)⟩ else .const 0
      else if (vbpUScaffPairs 3 L k₁ k₂).any (fun e => uEdgeVar N e.1 e.2 == idx) then .const 1 else .const 0
    refine ⟨m, σ, hm, fun {S} _ ι n x => ?_⟩
    change injHomPoly S (vbpUG (m n + 1) k₁ k₂) (vbpUH 3 (m n + 1) k₁ k₂) (fun j => (σ n j).eval ι x) = P.evalHom ι n x
    let L := m n + 1; let N := vbpUNumV 3 L k₁ k₂; let C := (L + 1) * 3
    have hL : 0 < L := Nat.succ_pos _; have hN : 0 < N := by dsimp [N, vbpUNumV]; omega
    have hsc : vbpUScaffProd S 3 L k₁ k₂ (fun j => (σ n j).eval ι x) = 1 := by
      unfold vbpUScaffProd; refine List.prod_eq_one fun s hs => ?_; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      have hmod : (uEdgeVar N e.1 e.2).1 % N = max e.1.1 e.2.1 := by
        dsimp only [uEdgeVar]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (max_lt e.1.isLt e.2.isLt)]
      change (σ n (uEdgeVar N e.1 e.2)).eval ι x = 1; dsimp only [σ]
      rw [ite_false'' (hmod ▸ Nat.not_lt.mpr (vbpUScaffPairs_max_ge (by omega) hL hk1_3 hk2_3 e he)),
        ite_true'' (List.any_eq_true.mpr ⟨e, he, beq_self_eq_true (uEdgeVar N e.1 e.2)⟩)]; simp [PProjAtom.eval]
    rw [vbpU_eval_eq_gridDP (by omega) hL hk1_3 hk1_odd hk2_3 hk2_odd hk_ne (fun j => (σ n j).eval ι x),
      hsc, one_mul, gridDP_eq_matProd 3 (by omega) _ L ⟨0, by omega⟩, ← hev ι n x]
    apply congrArg (fun M : Matrix (Fin 3) (Fin 3) S => M 0 0); apply congrArg List.prod
    apply List.ext_getElem; · simp [L, hlen n]
    · intro t ht _; simp only [List.length_ofFn] at ht; ext a b; simp only [List.getElem_ofFn, List.getElem_map]
      let u := vbpUCoreVert 3 L k₁ k₂ t a; let v := vbpUCoreVert 3 L k₁ k₂ (t + 1) b
      have hu_eq : u.1 = t * 3 + a.1 := by simp [u, vbpUCoreVert, (by omega : t ≤ L)]
      have hv_eq : v.1 = (t + 1) * 3 + b.1 := by simp [v, vbpUCoreVert, (by omega : t + 1 ≤ L)]
      have hvC : v.1 < C := by rw [hv_eq]; have := b.isLt; dsimp [C, L] at *; nlinarith
      obtain ⟨hd, hm'⟩ := uEdgeVar_div_mod (by rw [hu_eq, hv_eq, Nat.succ_mul]; have := a.isLt; omega : u.1 ≤ v.1)
      have hud := vbpUCoreVert_div_mod (L := L) (k₁ := k₁) (k₂ := k₂) (by omega : 0 < 3) (by omega : t ≤ L) a
      have hvd := vbpUCoreVert_div_mod (L := L) (k₁ := k₁) (k₂ := k₂) (by omega : 0 < 3) (by omega : t + 1 ≤ L) b
      dsimp only [L] at ht u v hu_eq hv_eq hvC hud hvd ⊢
      simp only [ht, ↓reduceDIte]; change (σ n (uEdgeVar N u v)).eval ι x = _; dsimp only [σ]
      rw [ite_true'' (hm' ▸ hvC), hd, hm', hud.1, hvd.1, ite_true'' rfl]
      simp only [List.getD_eq_getElem?_getD, hlen n, ht, List.getElem?_eq_getElem, Option.getD_some,
        evalMat, Matrix.of_apply]
      exact congrArg (PProjAtom.eval ι x)
        (congr (congrArg (GetElem.getElem (mats n) t (hlen n ▸ ht)) (Fin.ext hud.2)) (Fin.ext hvd.2))
  exact ⟨heq, ⟨hin_dh, hhard_dh⟩, heq ▸ ⟨hin_dh, hhard_dh⟩, ⟨hin_ih, hhard_ih⟩⟩
end PNP.CLV18VBPAndVNPCompleteHomomTheorem

