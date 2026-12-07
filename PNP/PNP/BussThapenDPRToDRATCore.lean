/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeletionAndSubstitutionRedundancyCore

/-!
# Compiling `DPR⁻` Refutations into `DRAT⁻` Refutations (Buss–Thapen Theorem 3.3, Core)

This module builds the line-level machinery behind Buss–Thapen, *"DRAT and Propagation Redundancy
Proofs Without New Variables"* (LMCS 17(2):12, 2021), Theorem 3.3: every `PR` inference inside a
deletion refutation can be replaced by polynomially many `RUP`, `RAT`, and deletion lines without
introducing any variable outside `Fin n`.

## Main Results

1. **Execution toolkit:** `runLines`, `linesSize`, appending, membership congruence of `RUP` /
   `RAT` / `PR` validity, `RUP` monotonicity in the clause set, threaded addition phases
   (`threadAdds`), deletion phases (`delsOf`), and covering certificates (`coverCert`,
   `ratLineCover`) for `RAT` steps whose resolvents are tautological or subsumed.
2. **Lemma 3.4 / 3.6 / 3.7 / 3.8 phases:** the variable-elimination set `Γ^(x)` built by resolvent
   `RUP` steps and deletions, the `PR0` property of `C` over `Γ^(x)`, the `HB18` construction
   using the eliminated variable `x` as the auxiliary variable, and recovery of `Γ` by `RAT` on `x`.
3. **Per-line compiler** `prToRatLines` with its specification `prToRatLines_spec`: on an
   unsatisfiable current clause list, the output is valid and ends in a permutation of `G ++ [C]`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.BussThapen

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR

/-- Reduce an `if` with a true decidable condition. -/
private theorem ite_pos_eq' {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

/-- Reduce an `if` with a false decidable condition. -/
private theorem ite_neg_eq' {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

/-! ## Section 1: Executing Deletion Lines -/

/-- Clause list obtained by executing deletion-proof lines `ls` from `F`. -/
def runLines {R : AddRule} {n : Nat} (F : CNF n) (ls : List (DelLine R n)) : CNF n :=
  ls.foldl (fun G d => d.next G) F

/-- Executing a cons of lines. -/
theorem runLines_cons {R : AddRule} {n : Nat} (F : CNF n) (d : DelLine R n) (ds : List (DelLine R n)) :
    runLines F (d :: ds) = runLines (d.next F) ds := rfl

/-- Executing an append of lines. -/
theorem runLines_append {R : AddRule} {n : Nat} (F : CNF n) (a b : List (DelLine R n)) :
    runLines F (a ++ b) = runLines (runLines F a) b := List.foldl_append

/-- Validity of an append of lines splits at the intermediate clause list. -/
theorem delLinesValid_append {R : AddRule} {n : Nat} :
    ∀ (a b : List (DelLine R n)) (F : CNF n),
      delLinesValid F (a ++ b) = (delLinesValid F a && delLinesValid (runLines F a) b)
  | [], b, F => by simp only [List.nil_append, delLinesValid, Bool.true_and]; rfl
  | d :: ds, b, F => by
      simp only [List.cons_append, delLinesValid, runLines_cons, delLinesValid_append ds b,
        Bool.and_assoc]

/-- Total size of a list of deletion-proof lines (the `DelProof.size` measure). -/
def linesSize {R : AddRule} {n : Nat} (ls : List (DelLine R n)) : Nat :=
  ls.foldl (fun acc d => acc + d.size) 0

/-- Shifting the accumulator of an additive fold. -/
private theorem foldl_add_shift' {β : Type} (f : β → Nat) :
    ∀ (xs : List β) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => (Nat.add_zero init).symm
  | x :: xs, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift' f xs (init + f x), foldl_add_shift' f xs (f x), Nat.add_assoc]

/-- Size of a cons of lines. -/
theorem linesSize_cons {R : AddRule} {n : Nat} (d : DelLine R n) (ds : List (DelLine R n)) :
    linesSize (d :: ds) = d.size + linesSize ds := by
  dsimp only [linesSize]
  rw [List.foldl_cons, foldl_add_shift', Nat.zero_add]

/-- Size of an append of lines. -/
theorem linesSize_append {R : AddRule} {n : Nat} :
    ∀ (a b : List (DelLine R n)), linesSize (a ++ b) = linesSize a + linesSize b
  | [], b => by simp only [List.nil_append]; exact (Nat.zero_add _).symm
  | d :: ds, b => by
      rw [List.cons_append, linesSize_cons, linesSize_cons, linesSize_append ds b, Nat.add_assoc]

/-- Uniformly bounded lines have total size at most `length * B`. -/
theorem linesSize_le {R : AddRule} {n : Nat} (B : Nat) :
    ∀ (ls : List (DelLine R n)), (∀ d ∈ ls, d.size ≤ B) → linesSize ls ≤ ls.length * B
  | [], _ => Nat.zero_le _
  | d :: ds, h => by
      rw [linesSize_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (ds.length * B)]
      exact Nat.add_le_add (h d List.mem_cons_self)
        (linesSize_le B ds (fun e he => h e (List.mem_cons_of_mem _ he)))

/-- Executing lines grows the clause list by at most one per line. -/
theorem runLines_length_le {R : AddRule} {n : Nat} :
    ∀ (ls : List (DelLine R n)) (F : CNF n), (runLines F ls).length ≤ F.length + ls.length
  | [], F => Nat.le_refl _
  | d :: ds, F => by
      rw [runLines_cons, List.length_cons]
      have h1 := runLines_length_le ds (d.next F)
      have h2 := delLine_next_length F d
      omega

/-! ## Section 2: Deletion Phases and Threaded Addition Phases -/

/-- Delete every clause of `S`, one copy each, in order. -/
def delsOf {R : AddRule} {n : Nat} (S : CNF n) : List (DelLine R n) :=
  S.map DelLine.del

/-- Deletion phases are always valid. -/
theorem delLinesValid_delsOf {R : AddRule} {n : Nat} :
    ∀ (S F : CNF n), delLinesValid F (delsOf (R := R) S) = true
  | [], _ => rfl
  | _ :: S, F => by
      simp only [delsOf, List.map_cons, delLinesValid, DelLine.isValid, Bool.true_and]
      exact delLinesValid_delsOf S _

/-- Deleting `S` from a permutation of `S ++ K` yields a permutation of `K`. -/
theorem runLines_delsOf_perm {R : AddRule} {n : Nat} :
    ∀ (S F K : CNF n), F.Perm (S ++ K) → (runLines F (delsOf (R := R) S)).Perm K
  | [], _, _, h => h
  | s :: S, F, K, h => by
      have h' : (F.erase s).Perm (S ++ K) := by
        have := h.erase s
        rwa [List.cons_append, List.erase_cons_head] at this
      exact runLines_delsOf_perm S (F.erase s) K h'

/-- Every deletion line has size `1`. -/
theorem size_of_mem_delsOf {R : AddRule} {n : Nat} {S : CNF n} {d : DelLine R n}
    (h : d ∈ delsOf S) : d.size = 1 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  rfl

/-- Number of deletion lines. -/
theorem length_delsOf {R : AddRule} {n : Nat} (S : CNF n) : (delsOf (R := R) S).length = S.length :=
  List.length_map _

/-- Threaded addition phase: each item `a` becomes the line `mk cur a`, where `cur` is the clause
list at that point. -/
def threadAdds {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) :
    CNF n → List α → List (DelLine ratRule n)
  | _, [] => []
  | cur, a :: as => .add (mk cur a) :: threadAdds mk (cur ++ [(mk cur a).clause]) as

/-- Length of a threaded addition phase. -/
theorem length_threadAdds {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) :
    ∀ (cur : CNF n) (as : List α), (threadAdds mk cur as).length = as.length
  | _, [] => rfl
  | cur, a :: as => by
      simp only [threadAdds, List.length_cons, length_threadAdds mk _ as]

/-- Specification of a threaded addition phase with a fixed clause map `g`: if each line is valid
over `F ++ X` for every `X` drawn from the phase's clauses, then the phase is valid and appends
exactly `as.map g`. -/
theorem threadAdds_spec_aux {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) (g : α → Clause n)
    (hg : ∀ cur a, (mk cur a).clause = g a) (F : CNF n) (all : List α)
    (hv : ∀ a ∈ all, ∀ X : CNF n, (∀ c ∈ X, c ∈ all.map g) →
      (mk (F ++ X) a).isValid (F ++ X) = true) :
    ∀ (as : List α) (X : CNF n), (∀ a ∈ as, a ∈ all) → (∀ c ∈ X, c ∈ all.map g) →
      delLinesValid (F ++ X) (threadAdds mk (F ++ X) as) = true ∧
      runLines (F ++ X) (threadAdds mk (F ++ X) as) = F ++ X ++ as.map g
  | [], X, _, _ => ⟨rfl, by simp only [threadAdds, List.map_nil, List.append_nil]; rfl⟩
  | a :: as, X, has, hX => by
      have ha := has a List.mem_cons_self
      have hX' : ∀ c ∈ X ++ [g a], c ∈ all.map g := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hX c h
        · rw [List.mem_singleton.mp h]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have ih := threadAdds_spec_aux mk g hg F all hv as (X ++ [g a])
        (fun b hb => has b (List.mem_cons_of_mem _ hb)) hX'
      have heq : F ++ X ++ [(mk (F ++ X) a).clause] = F ++ (X ++ [g a]) := by
        rw [hg, List.append_assoc]
      refine ⟨?_, ?_⟩
      · simp only [threadAdds, delLinesValid, DelLine.isValid, DelLine.next]
        rw [Bool.and_eq_true]
        refine ⟨hv a ha X hX, ?_⟩
        rw [heq]; exact ih.1
      · simp only [threadAdds, runLines_cons, DelLine.next]
        rw [heq, ih.2, List.map_cons, List.append_assoc, List.append_assoc, List.append_assoc,
          List.singleton_append]

/-- Specification of a threaded addition phase started at `F` (see `threadAdds_spec_aux`). -/
theorem threadAdds_spec {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) (g : α → Clause n)
    (hg : ∀ cur a, (mk cur a).clause = g a) (F : CNF n) (all : List α)
    (hv : ∀ a ∈ all, ∀ X : CNF n, (∀ c ∈ X, c ∈ all.map g) →
      (mk (F ++ X) a).isValid (F ++ X) = true) :
    delLinesValid F (threadAdds mk F all) = true ∧
      runLines F (threadAdds mk F all) = F ++ all.map g := by
  have h := threadAdds_spec_aux mk g hg F all hv all [] (fun _ ha => ha) (fun c hc => by cases hc)
  rw [List.append_nil] at h
  exact h

/-- Size bound for a threaded addition phase: if every line built over a clause list of length at
most `|F| + |all|` has size at most `B`, so does every line of the phase. -/
theorem threadAdds_size_aux {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) (F : CNF n)
    (all : List α) (B : Nat)
    (hs : ∀ a ∈ all, ∀ cur : CNF n, cur.length ≤ F.length + all.length → (mk cur a).size ≤ B) :
    ∀ (as : List α) (cur : CNF n), (∀ a ∈ as, a ∈ all) →
      cur.length + as.length ≤ F.length + all.length →
      ∀ d ∈ threadAdds mk cur as, d.size ≤ B
  | [], _, _, _, d, hd => by cases hd
  | a :: as, cur, has, hlen, d, hd => by
      simp only [threadAdds, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hs a (has a List.mem_cons_self) cur (by rw [List.length_cons] at hlen; omega)
      · refine threadAdds_size_aux mk F all B hs as _ (fun b hb => has b (List.mem_cons_of_mem _ hb))
          ?_ d hd
        rw [List.length_append, List.length_singleton]
        rw [List.length_cons] at hlen; omega

/-- Size bound for a threaded addition phase started at `F`. -/
theorem threadAdds_size {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) (F : CNF n)
    (all : List α) (B : Nat)
    (hs : ∀ a ∈ all, ∀ cur : CNF n, cur.length ≤ F.length + all.length → (mk cur a).size ≤ B) :
    ∀ d ∈ threadAdds mk F all, d.size ≤ B :=
  threadAdds_size_aux mk F all B hs all F (fun _ ha => ha) (Nat.le_refl _)

/-! ## Section 3: Membership Congruence, Monotonicity, and Covering Certificates -/

/-- `unitPropChain` is monotone in the clause set: it only tests membership. -/
theorem unitPropChain_mono {n : Nat} {F F' : CNF n} (h : ∀ E ∈ F, E ∈ F') :
    ∀ (steps : List (Clause n × Lit n)) (ρ ρ' : PartialAssign n),
      unitPropChain F ρ steps = some ρ' → unitPropChain F' ρ steps = some ρ'
  | [], _, _, hc => hc
  | (E, u) :: rest, ρ, ρ', hc => by
      dsimp only [unitPropChain] at hc ⊢
      cases hok : (memBool E F && isUnitClauseUnder ρ E u) with
      | false => rw [hok] at hc; cases hc
      | true =>
          have hok' : (memBool E F' && isUnitClauseUnder ρ E u) = true := by
            rw [Bool.and_eq_true] at hok ⊢
            exact ⟨memBool_iff.mpr (h E (memBool_iff.mp hok.1)), hok.2⟩
          rw [hok, ite_pos_eq' rfl] at hc
          rw [hok', ite_pos_eq' rfl]
          cases hru : ρ u.var with
          | some b =>
              rw [hru] at hc
              dsimp only at hc ⊢
              cases hbs : (b == u.sign) with
              | false => rw [hbs] at hc; cases hc
              | true =>
                  rw [hbs, ite_pos_eq' rfl] at hc
                  rw [ite_pos_eq' rfl]
                  exact unitPropChain_mono h rest ρ ρ' hc
          | none =>
              rw [hru] at hc
              exact unitPropChain_mono h rest _ ρ' hc

/-- `RUP` certificates stay valid when clauses are added to the clause set. -/
theorem rupCert_isValid_mono {n : Nat} {F F' : CNF n} (h : ∀ E ∈ F, E ∈ F') {C : Clause n}
    {cert : RUPCert n} (hv : cert.isValid F C = true) : cert.isValid F' C = true := by
  cases cert with
  | taut l => exact hv
  | chain steps conflict =>
      dsimp only [RUPCert.isValid] at hv ⊢
      cases hch : unitPropChain F (assignNegClause C) steps with
      | none => rw [hch] at hv; cases hv
      | some ρ' =>
          rw [hch] at hv
          rw [unitPropChain_mono h steps _ ρ' hch]
          dsimp only at hv ⊢
          rw [Bool.and_eq_true] at hv ⊢
          exact ⟨memBool_iff.mpr (h _ (memBool_iff.mp hv.1)), hv.2⟩

/-- `RUP` validity depends only on the members of the clause set. -/
theorem rupCert_isValid_congr {n : Nat} {F F' : CNF n} (h : ∀ E, E ∈ F ↔ E ∈ F') (C : Clause n)
    (cert : RUPCert n) : cert.isValid F C = cert.isValid F' C :=
  Bool.eq_iff_iff.mpr ⟨rupCert_isValid_mono (fun E hE => (h E).mp hE),
    rupCert_isValid_mono (fun E hE => (h E).mpr hE)⟩

/-- `RAT` line validity depends only on the members of the clause set. -/
theorem ratLine_isValid_congr {n : Nat} {F F' : CNF n} (h : ∀ E, E ∈ F ↔ E ∈ F')
    (l : RATLine n) : l.isValid F = l.isValid F' := by
  cases l with
  | rup C cert => exact rupCert_isValid_congr h C cert
  | rat C ℓ certs =>
      dsimp only [RATLine.isValid]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, rupCert_isValid_congr h]
      exact ⟨fun H D hD => H D ⟨(h D).mpr hD.1, hD.2⟩, fun H D hD => H D ⟨(h D).mp hD.1, hD.2⟩⟩

/-- Members of `F|_ω` depend only on the members of `F`. -/
theorem mem_reduceCNF_congr {n : Nat} {F F' : CNF n} (h : ∀ E, E ∈ F ↔ E ∈ F')
    (ω : PartialAssign n) (D' : Clause n) : D' ∈ reduceCNF ω F ↔ D' ∈ reduceCNF ω F' := by
  simp only [reduceCNF, List.mem_filterMap]
  exact ⟨fun ⟨D, hD, e⟩ => ⟨D, (h D).mp hD, e⟩, fun ⟨D, hD, e⟩ => ⟨D, (h D).mpr hD, e⟩⟩

/-- `PR` line validity depends only on the members of the clause set. -/
theorem prLine_isValid_congr {n : Nat} {F F' : CNF n} (h : ∀ E, E ∈ F ↔ E ∈ F')
    (l : PRLine n) : l.isValid F = l.isValid F' := by
  cases l with
  | rup C cert => exact rupCert_isValid_congr h C cert
  | pr C ω certs =>
      dsimp only [PRLine.isValid]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        rupCert_isValid_congr h]
      exact ⟨fun H D hD => H D ((mem_reduceCNF_congr h ω D).mpr hD),
        fun H D hD => H D ((mem_reduceCNF_congr h ω D).mp hD)⟩

/-- A clause containing a literal and its complement is tautological. -/
theorem isTautClause_of_mem {n : Nat} {C : Clause n} {l : Lit n} (h1 : l ∈ C) (h2 : l.neg ∈ C) :
    isTautClause C = true :=
  List.any_eq_true.mpr ⟨l, h1, memBool_iff.mpr h2⟩

/-- Covering certificate for `R` over `F`: subsumption by the first clause of `F` contained in `R`,
or a tautology certificate. -/
def coverCert {n : Nat} (F : CNF n) (R : Clause n) : RUPCert n :=
  match F.find? (fun E => E.all (fun l => memBool l R)) with
  | some E => subsumeCert R E
  | none => mkTautOrChain R (.chain [] [])

/-- Covering certificates have size at most `2`. -/
theorem coverCert_size {n : Nat} (F : CNF n) (R : Clause n) : (coverCert F R).size ≤ 2 := by
  dsimp only [coverCert]
  cases F.find? (fun E => E.all (fun l => memBool l R)) with
  | some E => exact subsumeCert_size_le R E
  | none =>
      dsimp only [mkTautOrChain, firstTautLit]
      cases R.find? (fun x : Lit n => memBool x.neg R) <;>
        dsimp only [RUPCert.size, List.length_nil] <;> omega

/-- Validity of covering certificates: `R` is tautological or contains some clause of `F`. -/
theorem coverCert_valid {n : Nat} {F : CNF n} {R : Clause n}
    (h : isTautClause R = true ∨ ∃ E ∈ F, ∀ l ∈ E, l ∈ R) : (coverCert F R).isValid F R = true := by
  dsimp only [coverCert]
  cases hf : F.find? (fun E => E.all (fun l => memBool l R)) with
  | some E =>
      have hE := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      exact subsumeCert_valid hE (fun l hl => memBool_iff.mp (List.all_eq_true.mp hp l hl))
  | none =>
      rcases h with ht | ⟨E, hE, hsub⟩
      · exact (taut_find_valid _ ht).2
      · exact absurd (List.all_eq_true.mpr fun l hl => memBool_iff.mpr (hsub l hl))
          (List.find?_eq_none.mp hf E hE)

/-- `RAT` certificates covering every clause of `F` containing `ℓ.neg`. -/
def ratCerts {n : Nat} (F : CNF n) (R : Clause n) (ℓ : Lit n) : List (Clause n × RUPCert n) :=
  (F.filter (fun D => memBool ℓ.neg D)).map
    (fun D => (D, coverCert F (R ++ D.filter (fun m => decide (m ≠ ℓ.neg)))))

/-- `RAT` line adding `R` on pivot `ℓ` with covering certificates computed over `F`. -/
def ratLineCover {n : Nat} (F : CNF n) (R : Clause n) (ℓ : Lit n) : RATLine n :=
  .rat R ℓ (ratCerts F R ℓ)

/-- Clause added by `ratLineCover`. -/
@[simp] theorem ratLineCover_clause {n : Nat} (F : CNF n) (R : Clause n) (ℓ : Lit n) :
    (ratLineCover F R ℓ).clause = R := rfl

/-- Validity of `ratLineCover`: every resolvent on `ℓ` with a clause of `F` is tautological or
contains a clause of `F`. -/
theorem ratLineCover_valid {n : Nat} {F : CNF n} {R : Clause n} {ℓ : Lit n} (hℓ : ℓ ∈ R)
    (h : ∀ D ∈ F, ℓ.neg ∈ D →
      isTautClause (R ++ D.filter (fun m => decide (m ≠ ℓ.neg))) = true ∨
        ∃ E ∈ F, ∀ l ∈ E, l ∈ R ++ D.filter (fun m => decide (m ≠ ℓ.neg))) :
    (ratLineCover F R ℓ).isValid F = true := by
  dsimp only [ratLineCover, RATLine.isValid]
  rw [Bool.and_eq_true]
  refine ⟨memBool_iff.mpr hℓ, List.all_eq_true.mpr fun D hD => ?_⟩
  obtain ⟨hDF, hneg⟩ := List.mem_filter.mp hD
  refine List.any_eq_true.mpr ⟨(D, coverCert F _), List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true rfl, coverCert_valid (h D hDF (memBool_iff.mp hneg))⟩

/-- Uniformly bounded certificate lists have total size at most `length * b`. -/
theorem certsSize_le_mul {n : Nat} (b : Nat) :
    ∀ (ps : List (Clause n × RUPCert n)), (∀ p ∈ ps, p.2.size ≤ b) → certsSize ps ≤ ps.length * b
  | [], _ => Nat.zero_le _
  | p :: ps, h => by
      rw [certsSize_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (ps.length * b)]
      exact Nat.add_le_add (h p List.mem_cons_self)
        (certsSize_le_mul b ps (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- `ratLineCover F R ℓ` has size at most `2 * |F| + 1`. -/
theorem ratLineCover_size {n : Nat} (F : CNF n) (R : Clause n) (ℓ : Lit n) :
    (ratLineCover F R ℓ).size ≤ 2 * F.length + 1 := by
  dsimp only [ratLineCover, RATLine.size]
  have h1 := certsSize_le_mul 2 (ratCerts F R ℓ) (fun p hp => by
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp hp
    exact coverCert_size _ _)
  have h2 : (ratCerts F R ℓ).length ≤ F.length := by
    dsimp only [ratCerts]; rw [List.length_map]; exact List.length_filter_le _ _
  have h3 := Nat.mul_le_mul_right 2 h2
  omega

/-- `RUP` line with a covering certificate computed over `F`. -/
def rupLineCover {n : Nat} (F : CNF n) (R : Clause n) : RATLine n :=
  .rup R (coverCert F R)

/-- Clause added by `rupLineCover`. -/
@[simp] theorem rupLineCover_clause {n : Nat} (F : CNF n) (R : Clause n) :
    (rupLineCover F R).clause = R := rfl

/-- `rupLineCover` has size at most `2`. -/
theorem rupLineCover_size {n : Nat} (F : CNF n) (R : Clause n) : (rupLineCover F R).size ≤ 2 :=
  coverCert_size F R

/-- Validity of `rupLineCover` when `R` is tautological or contains a clause of `F`. -/
theorem rupLineCover_valid {n : Nat} {F : CNF n} {R : Clause n}
    (h : isTautClause R = true ∨ ∃ E ∈ F, ∀ l ∈ E, l ∈ R) : (rupLineCover F R).isValid F = true :=
  coverCert_valid h

/-! ## Section 4: Literals of the Eliminated Variable, Restrictions, and `PR` Certificates -/

/-- Positive literal `x`. -/
abbrev posLit {n : Nat} (x : Fin n) : Lit n := ⟨x, true⟩

/-- Negative literal `¬x`. -/
abbrev negLit {n : Nat} (x : Fin n) : Lit n := ⟨x, false⟩

/-- Complement of `x` is `¬x`. -/
@[simp] theorem posLit_neg {n : Nat} (x : Fin n) : (posLit x).neg = negLit x := rfl

/-- Complement of `¬x` is `x`. -/
@[simp] theorem negLit_neg {n : Nat} (x : Fin n) : (negLit x).neg = posLit x := rfl

/-- `x` and `¬x` differ. -/
theorem posLit_ne_negLit {n : Nat} (x : Fin n) : posLit x ≠ negLit x := by
  intro h; injection h with _ h2; cases h2

/-- A literal on variable `x` is `x` or `¬x`. -/
theorem lit_eq_of_var_eq {n : Nat} {l : Lit n} {x : Fin n} (h : l.var = x) :
    l = posLit x ∨ l = negLit x := by
  rcases l with ⟨v, (_ | _)⟩
  · right; dsimp only at h; rw [h]
  · left; dsimp only at h; rw [h]

/-- Variable of a complemented literal. -/
@[simp] theorem lit_neg_var {n : Nat} (l : Lit n) : l.neg.var = l.var := rfl

/-- Sign of a complemented literal. -/
@[simp] theorem lit_neg_sign {n : Nat} (l : Lit n) : l.neg.sign = !l.sign := rfl

/-- `occursInClause` as an existential. -/
theorem occursInClause_iff {n : Nat} (x : Fin n) (D : Clause n) :
    occursInClause x D = true ↔ ∃ l ∈ D, l.var = x := by
  simp only [occursInClause, List.any_eq_true, decide_eq_true_eq]

/-- If `x` does not occur in `D`, no literal of `D` has variable `x`. -/
theorem var_ne_of_not_occurs {n : Nat} {x : Fin n} {D : Clause n}
    (h : occursInClause x D = false) {l : Lit n} (hl : l ∈ D) : l.var ≠ x := by
  intro hv
  have : occursInClause x D = true := (occursInClause_iff x D).mpr ⟨l, hl, hv⟩
  rw [h] at this; cases this

/-- If no literal of `D` has variable `x`, then `x` does not occur in `D`. -/
theorem not_occurs_of_var_ne {n : Nat} {x : Fin n} {D : Clause n} (h : ∀ l ∈ D, l.var ≠ x) :
    occursInClause x D = false := by
  cases hc : occursInClause x D with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hv⟩ := (occursInClause_iff x D).mp hc
      exact absurd hv (h l hl)

/-- Satisfaction of a clause by a partial assignment (some literal is set true). -/
def satBy {n : Nat} (ω : PartialAssign n) (D : Clause n) : Bool :=
  D.any (fun l => ω l.var == some l.sign)

/-- `satBy` as an existential. -/
theorem satBy_iff {n : Nat} (ω : PartialAssign n) (D : Clause n) :
    satBy ω D = true ↔ ∃ l ∈ D, ω l.var = some l.sign := by
  simp only [satBy, List.any_eq_true, beq_iff_eq]

/-- `satBy` agrees with `evalClausePartial · · = some true`. -/
theorem satBy_iff_evalClausePartial {n : Nat} (ω : PartialAssign n) (D : Clause n) :
    satBy ω D = true ↔ evalClausePartial ω D = some true := by
  rw [satBy_iff, evalClausePartial_eq_some_true_iff]

/-- Restriction `D|_ω` of a clause not satisfied by `ω` (drop the falsified literals). -/
def redBy {n : Nat} (ω : PartialAssign n) (D : Clause n) : Clause n :=
  D.filter (fun l => !(l.falsifiedBy ω))

/-- Members of `redBy ω D`. -/
theorem mem_redBy {n : Nat} {ω : PartialAssign n} {D : Clause n} {l : Lit n} :
    l ∈ redBy ω D ↔ l ∈ D ∧ ω l.var ≠ some (!l.sign) := by
  simp only [redBy, List.mem_filter, Lit.falsifiedBy, Bool.not_eq_true', beq_eq_false_iff_ne]

/-- `reduceClause` in terms of `satBy` and `redBy`. -/
theorem reduceClause_eq {n : Nat} (ω : PartialAssign n) (D : Clause n) :
    reduceClause ω D = if satBy ω D = true then none else some (redBy ω D) := by
  dsimp only [reduceClause]
  by_cases h : satBy ω D = true
  · rw [ite_pos_eq' h, ite_pos_eq' (beq_iff_eq.mpr ((satBy_iff_evalClausePartial ω D).mp h))]
  · rw [ite_neg_eq' h]
    have h2 : ¬ ((evalClausePartial ω D == some true) = true) := fun h' =>
      h ((satBy_iff_evalClausePartial ω D).mpr (beq_iff_eq.mp h'))
    rw [ite_neg_eq' h2]; rfl

/-- Members of `F|_ω`. -/
theorem mem_reduceCNF_iff {n : Nat} {ω : PartialAssign n} {F : CNF n} {D' : Clause n} :
    D' ∈ reduceCNF ω F ↔ ∃ D ∈ F, satBy ω D = false ∧ redBy ω D = D' := by
  simp only [reduceCNF, List.mem_filterMap, reduceClause_eq]
  constructor
  · rintro ⟨D, hD, he⟩
    by_cases h : satBy ω D = true
    · rw [ite_pos_eq' h] at he; cases he
    · rw [ite_neg_eq' h] at he
      injection he with he
      exact ⟨D, hD, Bool.eq_false_iff.mpr h, he⟩
  · rintro ⟨D, hD, hs, he⟩
    refine ⟨D, hD, ?_⟩
    rw [ite_neg_eq' (by rw [hs]; decide), he]

/-- Look up a valid `PR` certificate for `C ++ D'` among `certs`. -/
def lookupCert {n : Nat} (G : CNF n) (C : Clause n) (certs : List (Clause n × RUPCert n))
    (D' : Clause n) : RUPCert n :=
  match certs.find? (fun p => decide (p.1 = D') && p.2.isValid G (C ++ D')) with
  | some p => p.2
  | none => .chain [] []

/-- A certificate occurring in a list is no larger than the list's total size. -/
theorem size_le_certsSize {n : Nat} {p : Clause n × RUPCert n} :
    ∀ {ps : List (Clause n × RUPCert n)}, p ∈ ps → p.2.size ≤ certsSize ps
  | [], h => by cases h
  | q :: qs, h => by
      rw [certsSize_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (size_le_certsSize h') (Nat.le_add_left _ _)

/-- `lookupCert` has size at most `certsSize certs + 1`. -/
theorem lookupCert_size {n : Nat} (G : CNF n) (C : Clause n) (certs : List (Clause n × RUPCert n))
    (D' : Clause n) : (lookupCert G C certs D').size ≤ certsSize certs + 1 := by
  dsimp only [lookupCert]
  cases hf : certs.find? (fun p => decide (p.1 = D') && p.2.isValid G (C ++ D')) with
  | some p => exact Nat.le_succ_of_le (size_le_certsSize (List.mem_of_find?_eq_some hf))
  | none => dsimp only [RUPCert.size, List.length_nil]; omega

/-- `lookupCert` is valid whenever the `PR` certificate condition holds for `D'`. -/
theorem lookupCert_valid {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)}
    (hv : (reduceCNF ω G).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid G (C ++ D'))) = true)
    {D' : Clause n} (hD' : D' ∈ reduceCNF ω G) :
    (lookupCert G C certs D').isValid G (C ++ D') = true := by
  dsimp only [lookupCert]
  cases hf : certs.find? (fun p => decide (p.1 = D') && p.2.isValid G (C ++ D')) with
  | some p =>
      have hp := List.find?_some hf
      rw [Bool.and_eq_true] at hp
      exact hp.2
  | none =>
      obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv D' hD')
      exact absurd hpv (List.find?_eq_none.mp hf p hp)

/-! ## Section 5: The Heule–Biere Construction Over `Γ^(x)` (Buss–Thapen Lemma 3.4) -/

/-- Literals set true by a partial assignment, in variable order. -/
def omegaLits {n : Nat} (ω : PartialAssign n) : List (Lit n) :=
  (List.finRange n).filterMap (fun v => (ω v).map (fun b => (⟨v, b⟩ : Lit n)))

/-- Members of `omegaLits ω` are exactly the literals set true by `ω`. -/
theorem mem_omegaLits {n : Nat} {ω : PartialAssign n} {p : Lit n} :
    p ∈ omegaLits ω ↔ ω p.var = some p.sign := by
  simp only [omegaLits, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩
    cases hω : ω v with
    | none => rw [hω] at hv; cases hv
    | some b =>
        rw [hω] at hv
        injection hv with hv
        subst hv
        exact hω
  · intro h
    exact ⟨p.var, by rw [h]; rfl⟩

/-- `omegaLits ω` has at most `n` literals. -/
theorem length_omegaLits {n : Nat} (ω : PartialAssign n) : (omegaLits ω).length ≤ n := by
  have h := List.length_filterMap_le (fun v => (ω v).map (fun b => (⟨v, b⟩ : Lit n)))
    (List.finRange n)
  rw [List.length_finRange] at h
  exact h

/-- First literal of `E` set true by `ω` (defaulting to `x`). -/
def firstSatLit {n : Nat} (ω : PartialAssign n) (x : Fin n) (E : Clause n) : Lit n :=
  (E.find? (fun l => ω l.var == some l.sign)).getD (posLit x)

/-- If `ω` satisfies `E`, then `firstSatLit ω x E` is a literal of `E` set true by `ω`. -/
theorem firstSatLit_spec {n : Nat} {ω : PartialAssign n} {x : Fin n} {E : Clause n}
    (h : satBy ω E = true) :
    firstSatLit ω x E ∈ E ∧ ω (firstSatLit ω x E).var = some (firstSatLit ω x E).sign := by
  dsimp only [firstSatLit]
  cases hf : E.find? (fun l => ω l.var == some l.sign) with
  | some l =>
      exact ⟨List.mem_of_find?_eq_some hf,
        beq_iff_eq.mp (List.find?_some (p := fun l : Lit n => ω l.var == some l.sign) hf)⟩
  | none =>
      obtain ⟨l, hl, hs⟩ := (satBy_iff ω E).mp h
      exact absurd (beq_iff_eq.mpr hs) (List.find?_eq_none.mp hf l hl)

/-- Clauses of `H` satisfied by `ω`. -/
def l34Sat {n : Nat} (H : CNF n) (ω : PartialAssign n) : CNF n := H.filter (satBy ω)

/-- Clauses of `H` not satisfied by `ω`. -/
def l34Uns {n : Nat} (H : CNF n) (ω : PartialAssign n) : CNF n := H.filter (fun D => !satBy ω D)

/-- Step 1 clauses `D|_ω ∨ x` for the clauses `D` not satisfied by `ω`. -/
def l34S1c {n : Nat} (H : CNF n) (ω : PartialAssign n) (x : Fin n) : CNF n :=
  (l34Uns H ω).map (fun D => redBy ω D ++ [posLit x])

/-- Step 3 clauses `E ∨ ¬x` for the clauses `E` satisfied by `ω`. -/
def l34S3c {n : Nat} (H : CNF n) (ω : PartialAssign n) (x : Fin n) : CNF n :=
  (l34Sat H ω).map (fun E => E ++ [negLit x])

/-- Step 4 clauses `x ∨ p` for the literals `p` set true by `ω`. -/
def l34S4c {n : Nat} (ω : PartialAssign n) (x : Fin n) : CNF n :=
  (omegaLits ω).map (fun p => [posLit x, p])

/-- Clause list after Step 3 (the satisfied clauses of `H` deleted). -/
def l34K {n : Nat} (H : CNF n) (C : Clause n) (ω : PartialAssign n) (x : Fin n) : CNF n :=
  runLines (H ++ l34S1c H ω x ++ [C ++ [negLit x]] ++ l34S3c H ω x)
    (delsOf (R := ratRule) (l34Sat H ω))

/-- Step 5 line: re-derive `E` by resolving `E ∨ ¬x` with `x ∨ p`. -/
def l34s5Line {n : Nat} (ω : PartialAssign n) (x : Fin n) (E : Clause n) : RATLine n :=
  .rup E (resolveCert E [posLit x, firstSatLit ω x E] (E ++ [negLit x]) (posLit x))

/-- **Buss–Thapen Lemma 3.4 (after Heule–Biere):** `DRAT` lines deriving `H ∪ {C}` from `H`, where
`ω` witnesses that `C` is `PR` over `H` and `x` is a variable absent from `H` and `C`. -/
def lemma34Lines {n : Nat} (H : CNF n) (C : Clause n) (ω : PartialAssign n) (x : Fin n) :
    List (DelLine ratRule n) :=
  threadAdds (fun cur R => ratLineCover cur R (posLit x)) H (l34S1c H ω x) ++
  (threadAdds (fun cur R => ratLineCover cur R (negLit x)) (H ++ l34S1c H ω x)
    [C ++ [negLit x]] ++
  (threadAdds (fun cur R => rupLineCover cur R) (H ++ l34S1c H ω x ++ [C ++ [negLit x]])
    (l34S3c H ω x) ++
  (delsOf (l34Sat H ω) ++
  (threadAdds (fun cur p => ratLineCover cur [posLit x, p] p) (l34K H C ω x) (omegaLits ω) ++
  (threadAdds (fun _ E => l34s5Line ω x E) (l34K H C ω x ++ l34S4c ω x) ([C] ++ l34Sat H ω) ++
  delsOf (l34S1c H ω x ++ [C ++ [negLit x]] ++ l34S3c H ω x ++ l34S4c ω x))))))

/-- `H` is a permutation of its unsatisfied part followed by its satisfied part. -/
theorem perm_l34Uns_l34Sat {n : Nat} (H : CNF n) (ω : PartialAssign n) :
    H.Perm (l34Uns H ω ++ l34Sat H ω) :=
  ((List.filter_append_perm (satBy ω) H).symm.trans (List.perm_append_comm))

/-- Permutation by matching multiplicities. -/
theorem perm_of_count {n : Nat} {A B : CNF n} (h : ∀ a, A.count a = B.count a) : A.Perm B :=
  List.perm_iff_count.mpr h

/-- **Specification of `lemma34Lines` (Buss–Thapen Lemma 3.4):** if `x` occurs neither in `H` nor
in `C`, `ω x = none`, `ω ⊨ C`, and `C` is `PR0`-covered over `H` (every clause `D ∈ H` not satisfied
by `ω` has some `E ∈ H` with `E ⊆ C ∨ D|_ω`), then the lines are valid and end in a permutation of
`H ++ [C]`. -/
theorem lemma34Lines_spec {n : Nat} {H : CNF n} {C : Clause n} {ω : PartialAssign n} {x : Fin n}
    (hHx : ∀ D ∈ H, occursInClause x D = false) (hCx : occursInClause x C = false)
    (hωx : ω x = none) (hC : satBy ω C = true)
    (hpr0 : ∀ D ∈ H, satBy ω D = false → ∃ E ∈ H, ∀ l ∈ E, l ∈ C ++ redBy ω D) :
    delLinesValid H (lemma34Lines H C ω x) = true ∧
      (runLines H (lemma34Lines H C ω x)).Perm (H ++ [C]) := by
  have hU : ∀ D ∈ l34Uns H ω, D ∈ H ∧ satBy ω D = false := fun D hD => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hD
    exact ⟨h1, by simpa using h2⟩
  have hS : ∀ D ∈ l34Sat H ω, D ∈ H ∧ satBy ω D = true := fun D hD => List.mem_filter.mp hD
  have hS1 : ∀ R ∈ l34S1c H ω x, ∃ D ∈ l34Uns H ω, R = redBy ω D ++ [posLit x] := fun R hR => by
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hR; exact ⟨D, hD, rfl⟩
  have hS3 : ∀ R ∈ l34S3c H ω x, ∃ E ∈ l34Sat H ω, R = E ++ [negLit x] := fun R hR => by
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hR; exact ⟨D, hD, rfl⟩
  have hnoxH : ∀ D ∈ H, ∀ l ∈ D, l.var ≠ x := fun D hD _ hl => var_ne_of_not_occurs (hHx D hD) hl
  have hnoxC : ∀ l ∈ C, l.var ≠ x := fun _ hl => var_ne_of_not_occurs hCx hl
  -- Step 1: `D|_ω ∨ x` by `RAT` on `x` (vacuous: nothing contains `¬x`).
  have e1 := threadAdds_spec (fun cur R => ratLineCover cur R (posLit x)) id (fun _ _ => rfl) H
    (l34S1c H ω x) (by
      intro R hR X hX
      obtain ⟨D0, _, rfl⟩ := hS1 R hR
      refine ratLineCover_valid (List.mem_append_right _ List.mem_cons_self) ?_
      intro D hD hneg
      exfalso
      rw [posLit_neg] at hneg
      rcases List.mem_append.mp hD with hDH | hDX
      · exact hnoxH D hDH _ hneg rfl
      · have hDS := hX D hDX
        rw [List.map_id] at hDS
        obtain ⟨D1, hD1, rfl⟩ := hS1 D hDS
        rcases List.mem_append.mp hneg with h | h
        · exact hnoxH D1 (hU D1 hD1).1 _ (mem_redBy.mp h).1 rfl
        · exact posLit_ne_negLit x (List.mem_singleton.mp h).symm)
  -- Step 2: `C ∨ ¬x` by `RAT` on `¬x`, using the `PR0` covering.
  have e2 := threadAdds_spec (fun cur R => ratLineCover cur R (negLit x)) id (fun _ _ => rfl)
    (H ++ l34S1c H ω x) [C ++ [negLit x]] (by
      intro R hR X hX
      rw [List.mem_singleton.mp hR]
      refine ratLineCover_valid (List.mem_append_right _ List.mem_cons_self) ?_
      intro D hD hpos
      rw [negLit_neg] at hpos
      rcases List.mem_append.mp hD with hD' | hDX
      · rcases List.mem_append.mp hD' with hDH | hDS1
        · exact absurd rfl (hnoxH D hDH _ hpos)
        · obtain ⟨D0, hD0, rfl⟩ := hS1 D hDS1
          obtain ⟨E, hE, hEsub⟩ := hpr0 D0 (hU D0 hD0).1 (hU D0 hD0).2
          refine Or.inr ⟨E, List.mem_append_left _ (List.mem_append_left _ hE), fun l hl => ?_⟩
          rcases List.mem_append.mp (hEsub l hl) with hlC | hlr
          · exact List.mem_append_left _ (List.mem_append_left _ hlC)
          · refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_append_left _ hlr, ?_⟩)
            exact decide_eq_true fun heq =>
              hnoxH D0 (hU D0 hD0).1 l (mem_redBy.mp hlr).1 (by rw [heq]; rfl)
      · exfalso
        have hDS := hX D hDX
        rw [List.map_id, List.mem_singleton] at hDS
        subst hDS
        rcases List.mem_append.mp hpos with h | h
        · exact hnoxC _ h rfl
        · exact posLit_ne_negLit x (List.mem_singleton.mp h))
  -- Step 3: `E ∨ ¬x` by subsumption for every `E` satisfied by `ω`.
  have e3 := threadAdds_spec (fun cur R => rupLineCover cur R) id (fun _ _ => rfl)
    (H ++ l34S1c H ω x ++ [C ++ [negLit x]]) (l34S3c H ω x) (by
      intro R hR X _
      obtain ⟨E, hE, rfl⟩ := hS3 R hR
      exact rupLineCover_valid (Or.inr ⟨E, List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (hS E hE).1)),
        fun l hl => List.mem_append_left _ hl⟩))
  have hK : (l34K H C ω x).Perm
      (l34Uns H ω ++ l34S1c H ω x ++ [C ++ [negLit x]] ++ l34S3c H ω x) := by
    refine runLines_delsOf_perm (l34Sat H ω) _ _ (perm_of_count fun a => ?_)
    have := (perm_l34Uns_l34Sat H ω).count_eq a
    simp only [List.count_append] at this ⊢
    omega
  have hKmem : ∀ D ∈ l34K H C ω x, D ∈ l34Uns H ω ∨ D ∈ l34S1c H ω x ∨
      D = C ++ [negLit x] ∨ D ∈ l34S3c H ω x := by
    intro D hD
    have h := hK.mem_iff.mp hD
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hKS1 : ∀ D ∈ l34S1c H ω x, D ∈ l34K H C ω x := fun D hD =>
    hK.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hD)))
  have hKCx : C ++ [negLit x] ∈ l34K H C ω x :=
    hK.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hKS3 : ∀ D ∈ l34S3c H ω x, D ∈ l34K H C ω x := fun D hD =>
    hK.mem_iff.mpr (List.mem_append_right _ hD)
  -- Step 4: `x ∨ p` by `RAT` on `p` for every literal `p` set true by `ω`.
  have e4 := threadAdds_spec (fun cur p => ratLineCover cur [posLit x, p] p)
    (fun p => [posLit x, p]) (fun _ _ => rfl) (l34K H C ω x) (omegaLits ω) (by
      intro p hp X hX
      have hpω := mem_omegaLits.mp hp
      have hpx : p.var ≠ x := fun h => by rw [h, hωx] at hpω; cases hpω
      have hpn : ∀ D0, p.neg ∉ redBy ω D0 := fun D0 h =>
        (mem_redBy.mp h).2 (by rw [lit_neg_var, lit_neg_sign, Bool.not_not]; exact hpω)
      refine ratLineCover_valid (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      intro D hD hneg
      have htaut : negLit x ∈ D →
          isTautClause ([posLit x, p] ++ D.filter (fun m => decide (m ≠ p.neg))) = true :=
        fun hx => isTautClause_of_mem (l := posLit x) (List.mem_append_left _ List.mem_cons_self)
          (List.mem_append_right _ (List.mem_filter.mpr ⟨by rw [posLit_neg]; exact hx,
            decide_eq_true fun h => hpx (by rw [← lit_neg_var p, ← h]; rfl)⟩))
      rcases List.mem_append.mp hD with hDK | hDX
      · rcases hKmem D hDK with hDU | hDS1 | rfl | hDS3
        · refine Or.inr ⟨redBy ω D ++ [posLit x],
            List.mem_append_left _ (hKS1 _ (List.mem_map.mpr ⟨D, hDU, rfl⟩)), fun l hl => ?_⟩
          rcases List.mem_append.mp hl with hlr | hlx
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨(mem_redBy.mp hlr).1,
              decide_eq_true fun h => hpn D (by rw [← h]; exact hlr)⟩)
          · rw [List.mem_singleton.mp hlx]; exact List.mem_append_left _ List.mem_cons_self
        · obtain ⟨D0, _, rfl⟩ := hS1 D hDS1
          exfalso
          rcases List.mem_append.mp hneg with h | h
          · exact hpn D0 h
          · exact hpx (by simpa using congrArg Lit.var (List.mem_singleton.mp h))
        · exact Or.inl (htaut (List.mem_append_right _ List.mem_cons_self))
        · obtain ⟨E, _, rfl⟩ := hS3 D hDS3
          exact Or.inl (htaut (List.mem_append_right _ List.mem_cons_self))
      · exfalso
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hX D hDX)
        rcases List.mem_cons.mp hneg with h | h
        · exact hpx (by simpa using congrArg Lit.var h)
        · have hq' := mem_omegaLits.mp hq
          rw [← List.mem_singleton.mp h, lit_neg_var, lit_neg_sign, hpω] at hq'
          cases hps : p.sign <;> rw [hps] at hq' <;> cases hq')
  have e4' : runLines (l34K H C ω x)
      (threadAdds (fun cur p => ratLineCover cur [posLit x, p] p) (l34K H C ω x) (omegaLits ω)) =
      l34K H C ω x ++ l34S4c ω x := e4.2
  -- Step 5: re-derive `C` and the satisfied clauses by resolution on `x`.
  have e5 := threadAdds_spec (fun _ E => l34s5Line ω x E) id (fun _ _ => rfl)
    (l34K H C ω x ++ l34S4c ω x) ([C] ++ l34Sat H ω) (by
      intro E hE X _
      have hEsat : satBy ω E = true ∧ (∀ l ∈ E, l.var ≠ x) ∧
          E ++ [negLit x] ∈ l34K H C ω x := by
        rcases List.mem_append.mp hE with h | h
        · rw [List.mem_singleton.mp h]; exact ⟨hC, hnoxC, hKCx⟩
        · exact ⟨(hS E h).2, hnoxH E (hS E h).1, hKS3 _ (List.mem_map.mpr ⟨E, h, rfl⟩)⟩
      obtain ⟨hsat, hnox, hB⟩ := hEsat
      obtain ⟨hpE, hpω⟩ := firstSatLit_spec (x := x) hsat
      dsimp only [l34s5Line, RATLine.isValid]
      refine resolveCert_valid ?_ ?_ List.mem_cons_self ?_ ?_ ?_
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, mem_omegaLits.mpr hpω, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ hB)
      · intro l hl
        rcases List.mem_cons.mp hl with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [List.mem_singleton.mp h]; exact hpE)
      · intro l hl
        rcases List.mem_append.mp hl with h | h
        · exact Or.inr h
        · exact Or.inl (by rw [List.mem_singleton.mp h]; rfl)
      · intro l hl; exact hnox l hl)
  rw [List.map_id] at e1 e2 e3 e5
  have hKdef : runLines (H ++ l34S1c H ω x ++ [C ++ [negLit x]] ++ l34S3c H ω x)
      (delsOf (R := ratRule) (l34Sat H ω)) = l34K H C ω x := rfl
  refine ⟨?_, ?_⟩
  · unfold lemma34Lines
    rw [delLinesValid_append, e1.1, e1.2, Bool.true_and, delLinesValid_append, e2.1, e2.2,
      Bool.true_and, delLinesValid_append, e3.1, e3.2, Bool.true_and, delLinesValid_append,
      delLinesValid_delsOf, Bool.true_and, hKdef, delLinesValid_append, e4.1, e4', Bool.true_and,
      delLinesValid_append, e5.1, e5.2, Bool.true_and]
    exact delLinesValid_delsOf _ _
  · unfold lemma34Lines
    rw [runLines_append, e1.2, runLines_append, e2.2, runLines_append, e3.2, runLines_append,
      hKdef, runLines_append, e4', runLines_append, e5.2]
    refine (runLines_delsOf_perm _ _ (l34Uns H ω ++ ([C] ++ l34Sat H ω)) ?_).trans ?_
    · refine perm_of_count fun a => ?_
      have := hK.count_eq a
      simp only [List.count_append] at this ⊢
      omega
    · refine perm_of_count fun a => ?_
      have := (perm_l34Uns_l34Sat H ω).count_eq a
      simp only [List.count_append] at this ⊢
      omega

/-! ## Section 6: Variable Elimination `Γ^(x)` and the `PR0` Covering (Buss–Thapen Lemmas 3.7–3.8) -/

/-- `A` contains `x` but not `¬x`. -/
def posX {n : Nat} (x : Fin n) (A : Clause n) : Bool :=
  memBool (posLit x) A && !memBool (negLit x) A

/-- `A` contains `¬x` but not `x`. -/
def negX {n : Nat} (x : Fin n) (A : Clause n) : Bool :=
  memBool (negLit x) A && !memBool (posLit x) A

/-- `A` contains both `x` and `¬x`. -/
def bothX {n : Nat} (x : Fin n) (A : Clause n) : Bool :=
  memBool (posLit x) A && memBool (negLit x) A

/-- Resolvent `E ∨ F` of `x ∨ E` and `¬x ∨ F` on the variable `x`. -/
def resolventX {n : Nat} (x : Fin n) (A B : Clause n) : Clause n :=
  A.filter (fun l => decide (l ≠ posLit x)) ++ B.filter (fun l => decide (l ≠ negLit x))

/-- All pairs `(A, B)` of clauses of `G1` with `x ∈ A`, `¬x ∈ B` (non-tautological in `x`). -/
def resolventPairs {n : Nat} (x : Fin n) (G1 : CNF n) : List (Clause n × Clause n) :=
  (G1.filter (posX x)).flatMap (fun A => (G1.filter (negX x)).map (fun B => (A, B)))

/-- All resolvents on `x` of clauses of `G1`. -/
def resolventsX {n : Nat} (x : Fin n) (G1 : CNF n) : CNF n :=
  (resolventPairs x G1).map (fun p => resolventX x p.1 p.2)

/-- Clauses of `G1` mentioning the variable `x`. -/
def occX {n : Nat} (x : Fin n) (G1 : CNF n) : CNF n := G1.filter (fun A => occursInClause x A)

/-- Clauses of `G1` not mentioning the variable `x`. -/
def noX {n : Nat} (x : Fin n) (G1 : CNF n) : CNF n := G1.filter (fun A => !occursInClause x A)

/-- The clauses `C ∨ D|_ω` for `D|_ω ∈ G|_ω` (the set `Δ` of Buss–Thapen Lemma 3.7). -/
def deltaX {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n) : CNF n :=
  (reduceCNF ω G).map (fun D' => C ++ D')

/-- `G1` is a permutation of its clauses mentioning `x` followed by the others. -/
theorem perm_occX_noX {n : Nat} (x : Fin n) (G1 : CNF n) : G1.Perm (occX x G1 ++ noX x G1) :=
  (List.filter_append_perm (fun A => occursInClause x A) G1).symm

/-- `posX` unfolded. -/
theorem posX_iff {n : Nat} (x : Fin n) (A : Clause n) :
    posX x A = true ↔ posLit x ∈ A ∧ negLit x ∉ A := by
  simp only [posX, Bool.and_eq_true, Bool.not_eq_true', memBool_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rw [memBool_iff.mpr h] at h2; cases h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases h : memBool (negLit x) A with
    | false => rfl
    | true => exact absurd (memBool_iff.mp h) h2

/-- `negX` unfolded. -/
theorem negX_iff {n : Nat} (x : Fin n) (A : Clause n) :
    negX x A = true ↔ negLit x ∈ A ∧ posLit x ∉ A := by
  simp only [negX, Bool.and_eq_true, Bool.not_eq_true', memBool_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rw [memBool_iff.mpr h] at h2; cases h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases h : memBool (posLit x) A with
    | false => rfl
    | true => exact absurd (memBool_iff.mp h) h2

/-- `bothX` unfolded. -/
theorem bothX_iff {n : Nat} (x : Fin n) (A : Clause n) :
    bothX x A = true ↔ posLit x ∈ A ∧ negLit x ∈ A := by
  simp only [bothX, Bool.and_eq_true, memBool_iff]

/-- A clause mentioning `x` but not containing both `x` and `¬x` is `posX` or `negX`. -/
theorem posX_or_negX {n : Nat} {x : Fin n} {A : Clause n} (hocc : occursInClause x A = true)
    (hb : bothX x A = false) :
    (posLit x ∈ A ∧ negLit x ∉ A) ∨ (negLit x ∈ A ∧ posLit x ∉ A) := by
  obtain ⟨l, hl, hv⟩ := (occursInClause_iff x A).mp hocc
  have hnb : ¬ (posLit x ∈ A ∧ negLit x ∈ A) := fun h => by
    rw [(bothX_iff x A).mpr h] at hb; cases hb
  rcases lit_eq_of_var_eq hv with rfl | rfl
  · exact Or.inl ⟨hl, fun h => hnb ⟨hl, h⟩⟩
  · exact Or.inr ⟨hl, fun h => hnb ⟨h, hl⟩⟩

/-- Members of `resolventsX x G1`. -/
theorem mem_resolventsX {n : Nat} {x : Fin n} {G1 : CNF n} {E : Clause n} :
    E ∈ resolventsX x G1 ↔
      ∃ A ∈ G1, posX x A = true ∧ ∃ B ∈ G1, negX x B = true ∧ E = resolventX x A B := by
  simp only [resolventsX, resolventPairs, List.mem_map, List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨⟨A', B'⟩, ⟨A, ⟨hA, hpA⟩, ⟨B, ⟨hB, hnB⟩, hp⟩⟩, rfl⟩
    injection hp with h1 h2
    subst h1 h2
    exact ⟨A, hA, hpA, B, hB, hnB, rfl⟩
  · rintro ⟨A, hA, hpA, B, hB, hnB, rfl⟩
    exact ⟨(A, B), ⟨A, ⟨hA, hpA⟩, ⟨B, ⟨hB, hnB⟩, rfl⟩⟩, rfl⟩

/-- Resolvents of a `posX` and a `negX` clause do not mention `x`. -/
theorem resolventX_var_ne {n : Nat} {x : Fin n} {A B : Clause n} (hA : posX x A = true)
    (hB : negX x B = true) : ∀ l ∈ resolventX x A B, l.var ≠ x := by
  intro l hl hv
  have hA' := (posX_iff x A).mp hA
  have hB' := (negX_iff x B).mp hB
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨hlA, hne⟩ := List.mem_filter.mp h
    rcases lit_eq_of_var_eq hv with rfl | rfl
    · exact of_decide_eq_true hne rfl
    · exact hA'.2 hlA
  · obtain ⟨hlB, hne⟩ := List.mem_filter.mp h
    rcases lit_eq_of_var_eq hv with rfl | rfl
    · exact hB'.2 hlB
    · exact of_decide_eq_true hne rfl

/-- Members of `noX x G1` do not mention `x`. -/
theorem var_ne_of_mem_noX {n : Nat} {x : Fin n} {G1 : CNF n} {D : Clause n} (hD : D ∈ noX x G1) :
    ∀ l ∈ D, l.var ≠ x := by
  have h := (List.mem_filter.mp hD).2
  have h' : occursInClause x D = false := by simpa using h
  exact fun _ hl => var_ne_of_not_occurs h' hl

/-- Every clause of `deltaX G C ω` is satisfied by `ω` when `ω ⊨ C`. -/
theorem satBy_of_mem_deltaX {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n}
    (hC : satBy ω C = true) {D : Clause n} (hD : D ∈ deltaX G C ω) : satBy ω D = true := by
  obtain ⟨D', _, rfl⟩ := List.mem_map.mp hD
  obtain ⟨l, hl, hs⟩ := (satBy_iff ω C).mp hC
  exact (satBy_iff ω _).mpr ⟨l, List.mem_append_left _ hl, hs⟩

/-- `C ∨ D|_ω ∈ deltaX G C ω` for every `D ∈ G` not satisfied by `ω`. -/
theorem mem_deltaX_of {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n} {D : Clause n}
    (hD : D ∈ G) (hs : satBy ω D = false) : C ++ redBy ω D ∈ deltaX G C ω :=
  List.mem_map.mpr ⟨redBy ω D, mem_reduceCNF_iff.mpr ⟨D, hD, hs, rfl⟩, rfl⟩

/-- **Buss–Thapen Lemmas 3.7–3.8 (`PR0` covering over `Γ^(x)`):** with `G1 = G ++ Δ`, every clause
`D` of `Γ^(x) = noX x G1 ++ resolventsX x G1` not satisfied by `ω` contains a clause of `Γ^(x)`
inside `C ∨ D|_ω`, provided `ω ⊨ C`, `ω x = none`, and `x` does not occur in `C`. -/
theorem pr0_covering {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n} {x : Fin n}
    (hC : satBy ω C = true) (hωx : ω x = none) (hCx : occursInClause x C = false)
    (D : Clause n)
    (hD : D ∈ noX x (G ++ deltaX G C ω) ++ resolventsX x (G ++ deltaX G C ω))
    (hs : satBy ω D = false) :
    ∃ E ∈ noX x (G ++ deltaX G C ω) ++ resolventsX x (G ++ deltaX G C ω),
      ∀ l ∈ E, l ∈ C ++ redBy ω D := by
  have hnoxC : ∀ l ∈ C, l.var ≠ x := fun _ hl => var_ne_of_not_occurs hCx hl
  -- A clause of `G1` not satisfied by `ω` lies in `G`.
  have hinG : ∀ A ∈ G ++ deltaX G C ω, satBy ω A = false → A ∈ G := fun A hA hsA => by
    rcases List.mem_append.mp hA with h | h
    · exact h
    · rw [satBy_of_mem_deltaX hC h] at hsA; cases hsA
  have hx_nf : ∀ l : Lit n, l.var = x → ω l.var ≠ some (!l.sign) := fun l hl => by
    rw [hl, hωx]; exact fun h => by cases h
  rcases List.mem_append.mp hD with hDn | hDr
  · have hDG1 := (List.mem_filter.mp hDn).1
    have hDG := hinG D hDG1 hs
    refine ⟨C ++ redBy ω D, List.mem_append_left _ (List.mem_filter.mpr
      ⟨List.mem_append_right _ (mem_deltaX_of hDG hs), ?_⟩), fun l hl => hl⟩
    have hno : occursInClause x (C ++ redBy ω D) = false := not_occurs_of_var_ne fun l hl => by
      rcases List.mem_append.mp hl with h | h
      · exact hnoxC l h
      · exact var_ne_of_mem_noX hDn l (mem_redBy.mp h).1
    rw [hno]; rfl
  · obtain ⟨A, hA, hpA, B, hB, hnB, rfl⟩ := mem_resolventsX.mp hDr
    have hA' := (posX_iff x A).mp hpA
    have hB' := (negX_iff x B).mp hnB
    have hsA : satBy ω A = false := by
      cases h : satBy ω A with
      | false => rfl
      | true =>
          obtain ⟨l, hl, hls⟩ := (satBy_iff ω A).mp h
          have hlx : l ≠ posLit x := fun he => by rw [he, hωx] at hls; cases hls
          have : satBy ω (resolventX x A B) = true := (satBy_iff ω _).mpr
            ⟨l, List.mem_append_left _ (List.mem_filter.mpr ⟨hl, decide_eq_true hlx⟩), hls⟩
          rw [hs] at this; cases this
    have hsB : satBy ω B = false := by
      cases h : satBy ω B with
      | false => rfl
      | true =>
          obtain ⟨l, hl, hls⟩ := (satBy_iff ω B).mp h
          have hlx : l ≠ negLit x := fun he => by rw [he, hωx] at hls; cases hls
          have : satBy ω (resolventX x A B) = true := (satBy_iff ω _).mpr
            ⟨l, List.mem_append_right _ (List.mem_filter.mpr ⟨hl, decide_eq_true hlx⟩), hls⟩
          rw [hs] at this; cases this
    have hAG := hinG A hA hsA
    have hBG := hinG B hB hsB
    have hA'' : posX x (C ++ redBy ω A) = true := (posX_iff x _).mpr
      ⟨List.mem_append_right _ (mem_redBy.mpr ⟨hA'.1, hx_nf _ rfl⟩), fun h => by
        rcases List.mem_append.mp h with h | h
        · exact hnoxC _ h rfl
        · exact hA'.2 (mem_redBy.mp h).1⟩
    have hB'' : negX x (C ++ redBy ω B) = true := (negX_iff x _).mpr
      ⟨List.mem_append_right _ (mem_redBy.mpr ⟨hB'.1, hx_nf _ rfl⟩), fun h => by
        rcases List.mem_append.mp h with h | h
        · exact hnoxC _ h rfl
        · exact hB'.2 (mem_redBy.mp h).1⟩
    refine ⟨resolventX x (C ++ redBy ω A) (C ++ redBy ω B), List.mem_append_right _
      (mem_resolventsX.mpr ⟨_, List.mem_append_right _ (mem_deltaX_of hAG hsA), hA'',
        _, List.mem_append_right _ (mem_deltaX_of hBG hsB), hB'', rfl⟩), fun l hl => ?_⟩
    rcases List.mem_append.mp hl with h | h
    · obtain ⟨hl1, hne⟩ := List.mem_filter.mp h
      rcases List.mem_append.mp hl1 with h1 | h1
      · exact List.mem_append_left _ h1
      · obtain ⟨hlA, hlnf⟩ := mem_redBy.mp h1
        exact List.mem_append_right _ (mem_redBy.mpr
          ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hlA, hne⟩), hlnf⟩)
    · obtain ⟨hl1, hne⟩ := List.mem_filter.mp h
      rcases List.mem_append.mp hl1 with h1 | h1
      · exact List.mem_append_left _ h1
      · obtain ⟨hlB, hlnf⟩ := mem_redBy.mp h1
        exact List.mem_append_right _ (mem_redBy.mpr
          ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨hlB, hne⟩), hlnf⟩)

/-! ## Section 7: Recovering `Γ` From `Γ^(x)` by `RAT` on `x` (Buss–Thapen Lemma 3.6) -/

/-- Lemma 3.6 line for a clause mentioning `x` exactly one way: `RAT` on `x` or on `¬x`. -/
def mk36 {n : Nat} (x : Fin n) (cur : CNF n) (A : Clause n) : RATLine n :=
  if posX x A = true then ratLineCover cur A (posLit x) else ratLineCover cur A (negLit x)

/-- Clause added by `mk36`. -/
theorem mk36_clause {n : Nat} (x : Fin n) (cur : CNF n) (A : Clause n) :
    (mk36 x cur A).clause = A := by
  unfold mk36; split <;> rfl

/-- `RUP` line adding a tautological clause. -/
def tautLine {n : Nat} (_cur : CNF n) (T : Clause n) : RATLine n :=
  .rup T (mkTautOrChain T (.chain [] []))

/-- Clauses of `G1` mentioning `x` one way only. -/
def occOneX {n : Nat} (x : Fin n) (G1 : CNF n) : CNF n := (occX x G1).filter (fun A => !bothX x A)

/-- Clauses of `G1` containing both `x` and `¬x`. -/
def occBothX {n : Nat} (x : Fin n) (G1 : CNF n) : CNF n := (occX x G1).filter (bothX x)

/-- The clauses of `G1` mentioning `x` split into the two-way and the one-way ones. -/
theorem perm_occX_split {n : Nat} (x : Fin n) (G1 : CNF n) :
    (occX x G1).Perm (occBothX x G1 ++ occOneX x G1) :=
  (List.filter_append_perm (bothX x) (occX x G1)).symm

/-- **Buss–Thapen Lemma 3.6:** `DRAT` lines recovering the clauses of `G1` that mention `x`. -/
def lemma36Lines {n : Nat} (H4 : CNF n) (x : Fin n) (G1 : CNF n) : List (DelLine ratRule n) :=
  threadAdds (mk36 x) H4 (occOneX x G1) ++
  (threadAdds tautLine (H4 ++ occOneX x G1) (occBothX x G1) ++
  delsOf (resolventsX x G1))

/-- **Specification of `lemma36Lines`:** starting from a permutation of `Γ^(x) ++ [C]` with `x` not
occurring in `C`, the lines are valid and end in a permutation of `G1 ++ [C]`. -/
theorem lemma36Lines_spec {n : Nat} {H4 G1 : CNF n} {C : Clause n} {x : Fin n}
    (hH4 : H4.Perm (noX x G1 ++ resolventsX x G1 ++ [C])) (hCx : occursInClause x C = false) :
    delLinesValid H4 (lemma36Lines H4 x G1) = true ∧
      (runLines H4 (lemma36Lines H4 x G1)).Perm (G1 ++ [C]) := by
  have hnoH4 : ∀ D ∈ H4, ∀ l ∈ D, l.var ≠ x := by
    intro D hD
    have h := hH4.mem_iff.mp hD
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · exact var_ne_of_mem_noX h
    · obtain ⟨A, _, hpA, B, _, hnB, rfl⟩ := mem_resolventsX.mp h
      exact resolventX_var_ne hpA hnB
    · exact fun l hl => var_ne_of_not_occurs hCx hl
  have hRs : ∀ E ∈ resolventsX x G1, E ∈ H4 := fun E hE =>
    hH4.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hE))
  have hMn : ∀ A ∈ occOneX x G1,
      A ∈ G1 ∧ ((posLit x ∈ A ∧ negLit x ∉ A) ∨ (negLit x ∈ A ∧ posLit x ∉ A)) := by
    intro A hA
    obtain ⟨hAo, hAb⟩ := List.mem_filter.mp hA
    obtain ⟨hAG, hocc⟩ := List.mem_filter.mp hAo
    exact ⟨hAG, posX_or_negX hocc (by simpa using hAb)⟩
  have e1 := threadAdds_spec (mk36 x) id (fun cur A => mk36_clause x cur A) H4 (occOneX x G1) (by
    intro A hA X hX
    obtain ⟨hAG, hcl⟩ := hMn A hA
    have hXm : ∀ D ∈ X, D ∈ occOneX x G1 := fun D hD => by
      have := hX D hD; rwa [List.map_id] at this
    unfold mk36
    rcases hcl with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · rw [ite_pos_eq' ((posX_iff x A).mpr ⟨hp, hn⟩)]
      refine ratLineCover_valid hp ?_
      intro D hD hneg
      rw [posLit_neg] at hneg
      rcases List.mem_append.mp hD with hDH | hDX
      · exact absurd rfl (hnoH4 D hDH _ hneg)
      · obtain ⟨hDG, hDcl⟩ := hMn D (hXm D hDX)
        have hDn : negX x D = true := by
          rcases hDcl with ⟨_, h⟩ | h
          · exact absurd hneg h
          · exact (negX_iff x D).mpr h
        refine Or.inr ⟨resolventX x A D, List.mem_append_left _ (hRs _ (mem_resolventsX.mpr
          ⟨A, hAG, (posX_iff x A).mpr ⟨hp, hn⟩, D, hDG, hDn, rfl⟩)), fun l hl => ?_⟩
        rcases List.mem_append.mp hl with h | h
        · exact List.mem_append_left _ (List.mem_filter.mp h).1
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp h
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨h1, h2⟩)
    · rw [ite_neg_eq' (fun h => hp ((posX_iff x A).mp h).1)]
      refine ratLineCover_valid hn ?_
      intro D hD hpos
      rw [negLit_neg] at hpos
      rcases List.mem_append.mp hD with hDH | hDX
      · exact absurd rfl (hnoH4 D hDH _ hpos)
      · obtain ⟨hDG, hDcl⟩ := hMn D (hXm D hDX)
        have hDp : posX x D = true := by
          rcases hDcl with h | ⟨_, h⟩
          · exact (posX_iff x D).mpr h
          · exact absurd hpos h
        refine Or.inr ⟨resolventX x D A, List.mem_append_left _ (hRs _ (mem_resolventsX.mpr
          ⟨D, hDG, hDp, A, hAG, (negX_iff x A).mpr ⟨hn, hp⟩, rfl⟩)), fun l hl => ?_⟩
        rcases List.mem_append.mp hl with h | h
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp h
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨h1, h2⟩)
        · exact List.mem_append_left _ (List.mem_filter.mp h).1)
  have e2 := threadAdds_spec tautLine id (fun _ _ => rfl) (H4 ++ occOneX x G1) (occBothX x G1) (by
    intro T hT X _
    obtain ⟨_, hTb⟩ := List.mem_filter.mp hT
    obtain ⟨hp, hn⟩ := (bothX_iff x T).mp hTb
    exact (taut_find_valid _ (isTautClause_of_mem hp (by rw [posLit_neg]; exact hn))).2)
  rw [List.map_id] at e1 e2
  refine ⟨?_, ?_⟩
  · unfold lemma36Lines
    rw [delLinesValid_append, e1.1, e1.2, Bool.true_and, delLinesValid_append, e2.1, e2.2,
      Bool.true_and]
    exact delLinesValid_delsOf _ _
  · unfold lemma36Lines
    rw [runLines_append, e1.2, runLines_append, e2.2]
    refine (runLines_delsOf_perm _ _ (noX x G1 ++ [C] ++ occOneX x G1 ++ occBothX x G1) ?_).trans ?_
    · refine perm_of_count fun a => ?_
      have := hH4.count_eq a
      simp only [List.count_append] at this ⊢
      omega
    · refine perm_of_count fun a => ?_
      have h1 := (perm_occX_noX x G1).count_eq a
      have h2 := (perm_occX_split x G1).count_eq a
      simp only [List.count_append] at h1 h2 ⊢
      omega

/-! ## Section 8: The Per-Line Compiler for `PR` Steps (Buss–Thapen Theorem 3.3, One Step) -/

/-- Phase 1 (Lemma 3.7): add `Δ = C ∨ G|_ω` by `RUP`, reusing the `PR` certificates. -/
def deltaLines {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) : List (DelLine ratRule n) :=
  threadAdds (fun _ D' => .rup (C ++ D') (lookupCert G C certs D')) G (reduceCNF ω G)

/-- Phase 2: add every resolvent on `x` of `G1` by a single-resolution `RUP` step. -/
def resolventLines {n : Nat} (x : Fin n) (G1 : CNF n) : List (DelLine ratRule n) :=
  threadAdds (fun _ p => .rup (resolventX x p.1 p.2)
    (resolveCert (resolventX x p.1 p.2) p.1 p.2 (posLit x))) G1 (resolventPairs x G1)

/-- The clause list `G1 = G ++ Δ` after Phase 1. -/
def g1Of {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n) : CNF n :=
  G ++ deltaX G C ω

/-- The clause list after Phase 3 (a permutation of `Γ^(x)` for `Γ = G1`). -/
def hxOf {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n) (x : Fin n) : CNF n :=
  runLines (g1Of G C ω ++ resolventsX x (g1Of G C ω)) (delsOf (R := ratRule) (occX x (g1Of G C ω)))

/-- The clause list after the Lemma 3.4 phase. -/
def h4Of {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n) (x : Fin n) : CNF n :=
  runLines (hxOf G C ω x) (lemma34Lines (hxOf G C ω x) C ω x)

/-- **Main case of Theorem 3.3:** `x` is unassigned by `ω` and absent from `C`. Add `Δ`, pass to
`Γ^(x)`, add `C` by Lemma 3.4 with `x` as the auxiliary variable, recover `Γ` by Lemma 3.6, and
delete `Δ`. -/
def caseBLines {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (x : Fin n) : List (DelLine ratRule n) :=
  deltaLines G C ω certs ++
  (resolventLines x (g1Of G C ω) ++
  (delsOf (occX x (g1Of G C ω)) ++
  (lemma34Lines (hxOf G C ω x) C ω x ++
  (lemma36Lines (h4Of G C ω x) x (g1Of G C ω) ++
  delsOf (deltaX G C ω)))))

/-- Members of `resolventPairs x G1`. -/
theorem mem_resolventPairs {n : Nat} {x : Fin n} {G1 : CNF n} {p : Clause n × Clause n} :
    p ∈ resolventPairs x G1 →
      p.1 ∈ G1 ∧ posX x p.1 = true ∧ p.2 ∈ G1 ∧ negX x p.2 = true := by
  intro hp
  simp only [resolventPairs, List.mem_flatMap, List.mem_map, List.mem_filter] at hp
  obtain ⟨A, ⟨hA, hpA⟩, B, ⟨hB, hnB⟩, rfl⟩ := hp
  exact ⟨hA, hpA, hB, hnB⟩

/-- `hxOf` is a permutation of `Γ^(x) = noX x G1 ++ resolventsX x G1`. -/
theorem hxOf_perm {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n) (x : Fin n) :
    (hxOf G C ω x).Perm (noX x (g1Of G C ω) ++ resolventsX x (g1Of G C ω)) := by
  refine runLines_delsOf_perm _ _ _ (perm_of_count fun a => ?_)
  have := (perm_occX_noX x (g1Of G C ω)).count_eq a
  simp only [List.count_append] at this ⊢
  omega

/-- **Specification of the main case:** valid, and ends in a permutation of `G ++ [C]`. -/
theorem caseBLines_spec {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)} {x : Fin n} (hC : satBy ω C = true)
    (hv : (reduceCNF ω G).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid G (C ++ D'))) = true)
    (hωx : ω x = none) (hCx : occursInClause x C = false) :
    delLinesValid G (caseBLines G C ω certs x) = true ∧
      (runLines G (caseBLines G C ω certs x)).Perm (G ++ [C]) := by
  have e1 := threadAdds_spec (fun _ D' => RATLine.rup (C ++ D') (lookupCert G C certs D'))
    (fun D' => C ++ D') (fun _ _ => rfl) G (reduceCNF ω G) (by
      intro D' hD' X _
      exact rupCert_isValid_mono (fun E hE => List.mem_append_left _ hE) (lookupCert_valid hv hD'))
  have e1' : runLines G (deltaLines G C ω certs) = g1Of G C ω := e1.2
  have e1v : delLinesValid G (deltaLines G C ω certs) = true := e1.1
  have e2 := threadAdds_spec (fun _ p => RATLine.rup (resolventX x p.1 p.2)
      (resolveCert (resolventX x p.1 p.2) p.1 p.2 (posLit x))) (fun p => resolventX x p.1 p.2)
      (fun _ _ => rfl) (g1Of G C ω) (resolventPairs x (g1Of G C ω)) (by
      intro p hp X _
      obtain ⟨hA, hpA, hB, hnB⟩ := mem_resolventPairs hp
      have hA' := (posX_iff x p.1).mp hpA
      have hB' := (negX_iff x p.2).mp hnB
      refine resolveCert_valid (List.mem_append_left _ hA) (List.mem_append_left _ hB) hA'.1
        ?_ ?_ (resolventX_var_ne hpA hnB)
      · intro l hl
        by_cases he : l = posLit x
        · exact Or.inl he
        · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hl, decide_eq_true he⟩))
      · intro l hl
        by_cases he : l = negLit x
        · exact Or.inl (by rw [he]; rfl)
        · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hl, decide_eq_true he⟩)))
  have e2' : runLines (g1Of G C ω) (resolventLines x (g1Of G C ω)) =
      g1Of G C ω ++ resolventsX x (g1Of G C ω) := e2.2
  have e2v : delLinesValid (g1Of G C ω) (resolventLines x (g1Of G C ω)) = true := e2.1
  have hH := hxOf_perm G C ω x
  have e3 := lemma34Lines_spec (H := hxOf G C ω x) (C := C) (ω := ω) (x := x)
    (fun D hD => by
      rcases List.mem_append.mp (hH.mem_iff.mp hD) with h | h
      · exact not_occurs_of_var_ne (var_ne_of_mem_noX h)
      · obtain ⟨A, _, hpA, B, _, hnB, rfl⟩ := mem_resolventsX.mp h
        exact not_occurs_of_var_ne (resolventX_var_ne hpA hnB))
    hCx hωx hC
    (fun D hD hs => by
      obtain ⟨E, hE, hsub⟩ := pr0_covering hC hωx hCx D (hH.mem_iff.mp hD) hs
      exact ⟨E, hH.mem_iff.mpr hE, hsub⟩)
  have hH4 : (h4Of G C ω x).Perm (noX x (g1Of G C ω) ++ resolventsX x (g1Of G C ω) ++ [C]) :=
    e3.2.trans (hH.append_right [C])
  have e4 := lemma36Lines_spec hH4 hCx
  have hxdef : runLines (g1Of G C ω ++ resolventsX x (g1Of G C ω))
      (delsOf (R := ratRule) (occX x (g1Of G C ω))) = hxOf G C ω x := rfl
  have h4def : runLines (hxOf G C ω x) (lemma34Lines (hxOf G C ω x) C ω x) = h4Of G C ω x := rfl
  refine ⟨?_, ?_⟩
  · unfold caseBLines
    rw [delLinesValid_append, e1v, e1', Bool.true_and, delLinesValid_append, e2v, e2',
      Bool.true_and, delLinesValid_append, delLinesValid_delsOf, Bool.true_and, hxdef,
      delLinesValid_append, e3.1, h4def, Bool.true_and, delLinesValid_append, e4.1, Bool.true_and]
    exact delLinesValid_delsOf _ _
  · unfold caseBLines
    rw [runLines_append, e1', runLines_append, e2', runLines_append, hxdef, runLines_append,
      h4def, runLines_append]
    refine runLines_delsOf_perm _ _ _ (e4.2.trans (perm_of_count fun a => ?_))
    simp only [g1Of, List.count_append]
    omega

/-- **Degenerate case of Theorem 3.3:** some `D|_ω ∈ G|_ω` lies inside `C`, so `C` follows from
`C ∨ D|_ω` by subsumption. -/
def caseALines {n : Nat} (G : CNF n) (C : Clause n) (certs : List (Clause n × RUPCert n))
    (D' : Clause n) : List (DelLine ratRule n) :=
  [.add (.rup (C ++ D') (lookupCert G C certs D')), .add (.rup C (subsumeCert C (C ++ D')))] ++
    delsOf [C ++ D']

/-- **Specification of the degenerate case.** -/
theorem caseALines_spec {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)} {D' : Clause n}
    (hv : (reduceCNF ω G).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid G (C ++ D'))) = true)
    (hD' : D' ∈ reduceCNF ω G) (hsub : ∀ l ∈ D', l ∈ C) :
    delLinesValid G (caseALines G C certs D') = true ∧
      (runLines G (caseALines G C certs D')).Perm (G ++ [C]) := by
  have hrun : runLines G ([.add (.rup (C ++ D') (lookupCert G C certs D')),
      .add (.rup C (subsumeCert C (C ++ D')))] : List (DelLine ratRule n)) =
      G ++ [C ++ D'] ++ [C] := rfl
  refine ⟨?_, ?_⟩
  · unfold caseALines
    rw [delLinesValid_append, hrun, delLinesValid_delsOf, Bool.and_true]
    simp only [delLinesValid, DelLine.isValid, DelLine.next, Bool.and_true, Bool.and_eq_true]
    refine ⟨lookupCert_valid hv hD', subsumeCert_valid (List.mem_append_right _ List.mem_cons_self)
      fun l hl => ?_⟩
    rcases List.mem_append.mp hl with h | h
    · exact h
    · exact hsub l h
  · unfold caseALines
    rw [runLines_append, hrun]
    refine runLines_delsOf_perm _ _ _ (perm_of_count fun a => ?_)
    simp only [List.count_append]
    omega

/-- `assignNegClause C` assigns every variable occurring in `C`. -/
theorem assignNegClause_some_of_occurs {n : Nat} :
    ∀ {C : Clause n} {v : Fin n}, occursInClause v C = true → ∃ c, assignNegClause C v = some c
  | [], _, h => by cases h
  | l :: ls, v, h => by
      dsimp only [assignNegClause]
      by_cases hvl : v = l.var
      · subst hvl; exact ⟨_, assignSet_self _ _ _⟩
      · rw [assignSet_ne _ hvl]
        refine assignNegClause_some_of_occurs ((occursInClause_iff v ls).mpr ?_)
        obtain ⟨m, hm, hmv⟩ := (occursInClause_iff v (l :: ls)).mp h
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd hmv.symm hvl
        · exact ⟨m, hm', hmv⟩

/-- **Unsatisfiability forces the degenerate case:** if every variable unassigned by `ω` occurs in
`C` and `G` is unsatisfiable, then some `D|_ω ∈ G|_ω` lies inside `C`. -/
theorem exists_covered_of_unsat {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n}
    (hunsat : G.Unsatisfiable) (hall : ∀ v : Fin n, ω v = none → occursInClause v C = true) :
    ∃ D' ∈ reduceCNF ω G, ∀ l ∈ D', l ∈ C := by
  refine Classical.byContradiction fun hne => ?_
  have hne' : ∀ D' ∈ reduceCNF ω G, ∃ l ∈ D', l ∉ C := fun D' hD' =>
    Classical.byContradiction fun h => hne ⟨D', hD', fun l hl =>
      Classical.byContradiction fun hlC => h ⟨l, hl, hlC⟩⟩
  let β : Assignment n := fun v =>
    match ω v with
    | some b => b
    | none => (assignNegClause C v).getD false
  have hG : G.eval β = true := (CNF.eval_eq_true_iff G β).mpr fun D hD => by
    cases hs : satBy ω D with
    | true =>
        obtain ⟨l, hl, hls⟩ := (satBy_iff ω D).mp hs
        refine (Clause.eval_eq_true_iff D β).mpr ⟨l, hl, ?_⟩
        have hb : β l.var = l.sign := by simp only [β, hls]
        simp only [Lit.eval, hb, beq_self_eq_true]
    | false =>
        obtain ⟨l, hl, hlC⟩ := hne' (redBy ω D) (mem_reduceCNF_iff.mpr ⟨D, hD, hs, rfl⟩)
        obtain ⟨hlD, hlnf⟩ := mem_redBy.mp hl
        have hωl : ω l.var = none := by
          cases h : ω l.var with
          | none => rfl
          | some b =>
              exfalso
              have h1 : b ≠ l.sign := fun he => by
                have := (satBy_iff ω D).mpr ⟨l, hlD, by rw [h, he]⟩
                rw [hs] at this; cases this
              have h2 : b ≠ !l.sign := fun he => hlnf (by rw [h, he])
              cases b <;> cases hsg : l.sign <;> simp only [hsg] at h1 h2 <;> contradiction
        obtain ⟨c, hc⟩ := assignNegClause_some_of_occurs (hall l.var hωl)
        have hmem := assignNegClause_some_mem hc
        have hsc : l.sign = c := by
          cases hsg : l.sign <;> cases c <;> first
            | rfl
            | exact absurd (by rcases l with ⟨lv, ls⟩; dsimp only at hsg ⊢; rw [hsg]; exact hmem) hlC
        refine (Clause.eval_eq_true_iff D β).mpr ⟨l, hlD, ?_⟩
        have hb : β l.var = l.sign := by simp only [β, hωl, hc, Option.getD_some, hsc]
        simp only [Lit.eval, hb, beq_self_eq_true]
  have h0 := hunsat β
  rw [hG] at h0
  cases h0

/-- **Per-step compiler (Buss–Thapen Theorem 3.3):** `DRAT` lines replacing the `PR` step adding
`C` with witness `ω` and certificates `certs` over the current clause list `G`. -/
def prToRatLines {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) : List (DelLine ratRule n) :=
  match (List.finRange n).find? (fun v => (ω v).isNone && !occursInClause v C) with
  | some x => caseBLines G C ω certs x
  | none =>
      match (reduceCNF ω G).find? (fun D' => D'.all (fun l => memBool l C)) with
      | some D' => caseALines G C certs D'
      | none => [.add (.rup C (.chain [] []))]

/-- **Specification of the per-step compiler:** on an unsatisfiable clause list `G` (as along any
refutation), a valid `PR` step is replaced by valid `DRAT` lines ending in a permutation of
`G ++ [C]`. -/
theorem prToRatLines_spec {n : Nat} {G : CNF n} {C : Clause n} {ω : PartialAssign n}
    {certs : List (Clause n × RUPCert n)} (hv : PRLine.isValid G (.pr C ω certs) = true)
    (hunsat : G.Unsatisfiable) :
    delLinesValid G (prToRatLines G C ω certs) = true ∧
      (runLines G (prToRatLines G C ω certs)).Perm (G ++ [C]) := by
  simp only [PRLine.isValid, Bool.and_eq_true] at hv
  have hC : satBy ω C = true := (satBy_iff_evalClausePartial ω C).mpr (beq_iff_eq.mp hv.1)
  unfold prToRatLines
  cases hx : (List.finRange n).find? (fun v => (ω v).isNone && !occursInClause v C) with
  | some x =>
      have hp := List.find?_some hx
      rw [Bool.and_eq_true] at hp
      exact caseBLines_spec hC hv.2 (Option.isNone_iff_eq_none.mp hp.1) (by simpa using hp.2)
  | none =>
      have hall : ∀ v, ω v = none → occursInClause v C = true := fun v hv0 => by
        have h := List.find?_eq_none.mp hx v (List.mem_finRange v)
        rw [hv0] at h
        simpa using h
      cases hD : (reduceCNF ω G).find? (fun D' => D'.all (fun l => memBool l C)) with
      | some D' =>
          exact caseALines_spec hv.2 (List.mem_of_find?_eq_some hD)
            (fun l hl => memBool_iff.mp (List.all_eq_true.mp
              (List.find?_some (p := fun D' : Clause n => D'.all (fun l => memBool l C)) hD) l hl))
      | none =>
          exfalso
          obtain ⟨D', hD', hsub⟩ := exists_covered_of_unsat hunsat hall
          exact List.find?_eq_none.mp hD D' hD'
            (List.all_eq_true.mpr fun l hl => memBool_iff.mpr (hsub l hl))

/-! ## Section 9: Size Accounting for the Per-Step Compiler -/

/-- Cost discipline for a run of lines: every line has size at most `2 * |cur| + c0`, where `cur`
is the clause list at that line. -/
def CostOK {R : AddRule} {n : Nat} (c0 : Nat) : CNF n → List (DelLine R n) → Prop
  | _, [] => True
  | F, d :: ds => d.size ≤ 2 * F.length + c0 ∧ CostOK c0 (d.next F) ds

/-- Cost discipline composes along appends. -/
theorem costOK_append {R : AddRule} {n : Nat} (c0 : Nat) :
    ∀ (a b : List (DelLine R n)) (F : CNF n), CostOK c0 F a → CostOK c0 (runLines F a) b →
      CostOK c0 F (a ++ b)
  | [], _, _, _, hb => hb
  | d :: ds, b, F, ⟨hd, hds⟩, hb => ⟨hd, costOK_append c0 ds b (d.next F) hds hb⟩

/-- Under the cost discipline, every line has size at most `2 * (|F| + |ls|) + c0`. -/
theorem costOK_bound {R : AddRule} {n : Nat} (c0 : Nat) :
    ∀ (ls : List (DelLine R n)) (F : CNF n), CostOK c0 F ls →
      ∀ d ∈ ls, d.size ≤ 2 * (F.length + ls.length) + c0
  | [], _, _, d, hd => by cases hd
  | e :: es, F, ⟨he, hes⟩, d, hd => by
      rw [List.length_cons]
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · have h1 := costOK_bound c0 es (e.next F) hes d hd'
        have h2 := delLine_next_length F e
        omega

/-- Deletion phases satisfy the cost discipline when `1 ≤ c0`. -/
theorem costOK_delsOf {R : AddRule} {n : Nat} (c0 : Nat) (h : 1 ≤ c0) :
    ∀ (S F : CNF n), CostOK (R := R) c0 F (delsOf S)
  | [], _ => trivial
  | _ :: S, _ => ⟨Nat.le_trans h (Nat.le_add_left _ _), costOK_delsOf c0 h S _⟩

/-- Threaded addition phases satisfy the cost discipline when each line does. -/
theorem costOK_threadAdds {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) (c0 : Nat)
    (hs : ∀ cur a, (mk cur a).size ≤ 2 * cur.length + c0) :
    ∀ (F : CNF n) (as : List α), CostOK c0 F (threadAdds mk F as)
  | _, [] => trivial
  | F, a :: as => ⟨hs F a, costOK_threadAdds mk c0 hs _ as⟩

/-- Executing a threaded addition phase appends its clauses (no validity needed). -/
theorem runLines_threadAdds {α : Type} {n : Nat} (mk : CNF n → α → RATLine n) (g : α → Clause n)
    (hg : ∀ cur a, (mk cur a).clause = g a) :
    ∀ (F : CNF n) (as : List α), runLines F (threadAdds mk F as) = F ++ as.map g
  | F, [] => by simp only [threadAdds, List.map_nil, List.append_nil]; rfl
  | F, a :: as => by
      simp only [threadAdds, runLines_cons, DelLine.next]
      have heq : F ++ [(mk F a).clause] = F ++ [g a] := by rw [hg]
      rw [heq, runLines_threadAdds mk g hg (F ++ [g a]) as, List.map_cons, List.append_assoc,
        List.singleton_append]

/-- `ratLineCover` obeys the cost discipline for `c0 ≥ 1`. -/
theorem ratLineCover_cost {n : Nat} (c0 : Nat) (h : 1 ≤ c0) (cur : CNF n) (R : Clause n)
    (ℓ : Lit n) : (ratLineCover cur R ℓ).size ≤ 2 * cur.length + c0 := by
  have := ratLineCover_size cur R ℓ; omega

/-- Small certificate lines obey the cost discipline for `c0 ≥ 2`. -/
theorem small_cost {n : Nat} (c0 : Nat) (h : 2 ≤ c0) (cur : CNF n) {s : Nat} (hs : s ≤ 2) :
    s ≤ 2 * cur.length + c0 := by omega

/-- `mkTautOrChain T (.chain [] [])` has size at most `2`. -/
theorem tautLine_size {n : Nat} (cur : CNF n) (T : Clause n) : (tautLine cur T).size ≤ 2 := by
  change (mkTautOrChain T (.chain [] [])).size ≤ 2
  dsimp only [mkTautOrChain, firstTautLit]
  cases T.find? (fun x : Lit n => memBool x.neg T) <;>
    dsimp only [RUPCert.size, List.length_nil] <;> omega

/-- Cost discipline for the Lemma 3.4 phase. -/
theorem lemma34Lines_cost {n : Nat} (c0 : Nat) (hc : 2 ≤ c0) (H : CNF n) (C : Clause n)
    (ω : PartialAssign n) (x : Fin n) : CostOK c0 H (lemma34Lines H C ω x) := by
  have hrat : ∀ (ℓ : Lit n) (cur : CNF n) (R : Clause n),
      (ratLineCover cur R ℓ).size ≤ 2 * cur.length + c0 :=
    fun ℓ cur R => ratLineCover_cost c0 (by omega) cur R ℓ
  have r1 : runLines H (threadAdds (fun cur R => ratLineCover cur R (posLit x)) H (l34S1c H ω x)) =
      H ++ l34S1c H ω x := by
    rw [runLines_threadAdds _ id (fun _ _ => rfl), List.map_id]
  have r2 : runLines (H ++ l34S1c H ω x) (threadAdds (fun cur R => ratLineCover cur R (negLit x))
      (H ++ l34S1c H ω x) [C ++ [negLit x]]) = H ++ l34S1c H ω x ++ [C ++ [negLit x]] := by
    rw [runLines_threadAdds _ id (fun _ _ => rfl), List.map_id]
  have r3 : runLines (H ++ l34S1c H ω x ++ [C ++ [negLit x]])
      (threadAdds (fun cur R => rupLineCover cur R) (H ++ l34S1c H ω x ++ [C ++ [negLit x]])
        (l34S3c H ω x)) = H ++ l34S1c H ω x ++ [C ++ [negLit x]] ++ l34S3c H ω x := by
    rw [runLines_threadAdds _ id (fun _ _ => rfl), List.map_id]
  have r4 : runLines (l34K H C ω x) (threadAdds (fun cur p => ratLineCover cur [posLit x, p] p)
      (l34K H C ω x) (omegaLits ω)) = l34K H C ω x ++ l34S4c ω x :=
    runLines_threadAdds _ (fun p => [posLit x, p]) (fun _ _ => rfl) _ _
  have r5 : runLines (l34K H C ω x ++ l34S4c ω x) (threadAdds (fun _ E => l34s5Line ω x E)
      (l34K H C ω x ++ l34S4c ω x) ([C] ++ l34Sat H ω)) =
      l34K H C ω x ++ l34S4c ω x ++ ([C] ++ l34Sat H ω) := by
    rw [runLines_threadAdds _ id (fun _ _ => rfl), List.map_id]
  have hKdef : runLines (H ++ l34S1c H ω x ++ [C ++ [negLit x]] ++ l34S3c H ω x)
      (delsOf (R := ratRule) (l34Sat H ω)) = l34K H C ω x := rfl
  unfold lemma34Lines
  refine costOK_append c0 _ _ _ (costOK_threadAdds _ c0 (fun cur R => hrat _ cur R) _ _) ?_
  rw [r1]
  refine costOK_append c0 _ _ _ (costOK_threadAdds _ c0 (fun cur R => hrat _ cur R) _ _) ?_
  rw [r2]
  refine costOK_append c0 _ _ _ (costOK_threadAdds _ c0
    (fun cur R => small_cost c0 hc cur (rupLineCover_size cur R)) _ _) ?_
  rw [r3]
  refine costOK_append c0 _ _ _ (costOK_delsOf c0 (by omega) _ _) ?_
  rw [hKdef]
  refine costOK_append c0 _ _ _ (costOK_threadAdds _ c0 (fun cur p => hrat _ cur _) _ _) ?_
  rw [r4]
  refine costOK_append c0 _ _ _ (costOK_threadAdds (fun _ E => l34s5Line ω x E) c0
    (fun cur E => small_cost c0 hc cur (resolveCert_size_le _ _ _ _)) _ _) ?_
  rw [r5]
  exact costOK_delsOf c0 (by omega) _ _

/-- Cost discipline for the Lemma 3.6 phase. -/
theorem lemma36Lines_cost {n : Nat} (c0 : Nat) (hc : 2 ≤ c0) (H4 : CNF n) (x : Fin n)
    (G1 : CNF n) : CostOK c0 H4 (lemma36Lines H4 x G1) := by
  have r1 : runLines H4 (threadAdds (mk36 x) H4 (occOneX x G1)) = H4 ++ occOneX x G1 := by
    rw [runLines_threadAdds _ id (fun cur A => mk36_clause x cur A), List.map_id]
  have r2 : runLines (H4 ++ occOneX x G1) (threadAdds tautLine (H4 ++ occOneX x G1)
      (occBothX x G1)) = H4 ++ occOneX x G1 ++ occBothX x G1 := by
    rw [runLines_threadAdds _ id (fun _ _ => rfl), List.map_id]
  unfold lemma36Lines
  refine costOK_append c0 _ _ _ (costOK_threadAdds _ c0 (fun cur A => ?_) _ _) ?_
  · unfold mk36
    split
    · exact ratLineCover_cost c0 (by omega) cur A _
    · exact ratLineCover_cost c0 (by omega) cur A _
  rw [r1]
  refine costOK_append c0 _ _ _ (costOK_threadAdds _ c0
    (fun cur T => small_cost c0 hc cur (tautLine_size cur T)) _ _) ?_
  rw [r2]
  exact costOK_delsOf c0 (by omega) _ _

/-- Cost discipline for the main case, with `c0 = certsSize certs + 2`. -/
theorem caseBLines_cost {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (x : Fin n) :
    CostOK (certsSize certs + 2) G (caseBLines G C ω certs x) := by
  have hc : 2 ≤ certsSize certs + 2 := Nat.le_add_left _ _
  have r1 : runLines G (deltaLines G C ω certs) = g1Of G C ω :=
    runLines_threadAdds _ (fun D' => C ++ D') (fun _ _ => rfl) _ _
  have r2 : runLines (g1Of G C ω) (resolventLines x (g1Of G C ω)) =
      g1Of G C ω ++ resolventsX x (g1Of G C ω) :=
    runLines_threadAdds _ (fun p : Clause n × Clause n => resolventX x p.1 p.2) (fun _ _ => rfl) _ _
  have hxdef : runLines (g1Of G C ω ++ resolventsX x (g1Of G C ω))
      (delsOf (R := ratRule) (occX x (g1Of G C ω))) = hxOf G C ω x := rfl
  have h4def : runLines (hxOf G C ω x) (lemma34Lines (hxOf G C ω x) C ω x) = h4Of G C ω x := rfl
  unfold caseBLines
  refine costOK_append _ _ _ _ (costOK_threadAdds _ _ (fun cur D' => ?_) _ _) ?_
  · have := lookupCert_size G C certs D'
    change (lookupCert G C certs D').size ≤ _
    omega
  rw [r1]
  refine costOK_append _ _ _ _ (costOK_threadAdds (fun _ (p : Clause n × Clause n) =>
    RATLine.rup (resolventX x p.1 p.2) (resolveCert (resolventX x p.1 p.2) p.1 p.2 (posLit x))) _
    (fun cur p => small_cost _ hc cur (resolveCert_size_le _ _ _ _)) _ _) ?_
  rw [r2]
  refine costOK_append _ _ _ _ (costOK_delsOf _ (by omega) _ _) ?_
  rw [hxdef]
  refine costOK_append _ _ _ _ (lemma34Lines_cost _ hc _ C ω x) ?_
  rw [h4def]
  refine costOK_append _ _ _ _ (lemma36Lines_cost _ hc _ x _) ?_
  exact costOK_delsOf _ (by omega) _ _

/-- Cost discipline for the per-step compiler, with `c0 = certsSize certs + 2`. -/
theorem prToRatLines_cost {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) :
    CostOK (certsSize certs + 2) G (prToRatLines G C ω certs) := by
  unfold prToRatLines
  split
  · exact caseBLines_cost G C ω certs _
  · split
    · rename_i D' _
      refine ⟨?_, ?_, ?_⟩
      · have := lookupCert_size G C certs D'
        change (lookupCert G C certs D').size ≤ _
        omega
      · have := subsumeCert_size_le C (C ++ D')
        change (subsumeCert C (C ++ D')).size ≤ _
        omega
      · exact costOK_delsOf _ (by omega) _ _
    · refine ⟨?_, trivial⟩
      change RUPCert.size (.chain [] []) ≤ _
      dsimp only [RUPCert.size, List.length_nil]
      omega

/-- Length of the Lemma 3.4 phase. -/
theorem length_lemma34Lines {n : Nat} (H : CNF n) (C : Clause n) (ω : PartialAssign n)
    (x : Fin n) : (lemma34Lines H C ω x).length ≤ 4 * H.length + 2 * n + 3 := by
  have hHl := (perm_l34Uns_l34Sat H ω).length_eq
  have ho := length_omegaLits ω
  unfold lemma34Lines
  simp only [List.length_append, length_threadAdds, length_delsOf, l34S1c, l34S3c, l34S4c,
    List.length_map, List.length_cons, List.length_nil, List.length_singleton] at hHl ⊢
  omega

/-- Length of a pair list built by `flatMap` and `map`. -/
theorem length_flatMap_map {α β γ : Type} (f : α → β → γ) (m : List β) :
    ∀ (l : List α), (l.flatMap (fun a => m.map (f a))).length = l.length * m.length
  | [] => by simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | a :: as => by
      rw [List.flatMap_cons, List.length_append, List.length_map, length_flatMap_map f m as,
        List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Number of resolvent pairs is at most `|G1|²`. -/
theorem length_resolventPairs_le {n : Nat} (x : Fin n) (G1 : CNF n) :
    (resolventPairs x G1).length ≤ G1.length * G1.length := by
  unfold resolventPairs
  rw [length_flatMap_map (fun A B => (A, B))]
  exact Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)

/-- Length of the per-step compiler output: at most `24 (|G| + n + 1)²`. -/
theorem length_prToRatLines {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) :
    (prToRatLines G C ω certs).length ≤ 24 * ((G.length + n + 1) * (G.length + n + 1)) := by
  have hpos : 3 ≤ 24 * ((G.length + n + 1) * (G.length + n + 1)) := by
    have : 1 ≤ (G.length + n + 1) * (G.length + n + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  unfold prToRatLines
  split
  · rename_i x _
    have hΔ : (reduceCNF ω G).length ≤ G.length := List.length_filterMap_le _ _
    have hg : (g1Of G C ω).length ≤ 2 * G.length := by
      unfold g1Of deltaX; rw [List.length_append, List.length_map]; omega
    have hRs : (resolventPairs x (g1Of G C ω)).length ≤
        (g1Of G C ω).length * (g1Of G C ω).length := length_resolventPairs_le x _
    have hocc : (occX x (g1Of G C ω)).length ≤ (g1Of G C ω).length := List.length_filter_le _ _
    have hone : (occOneX x (g1Of G C ω)).length ≤ (g1Of G C ω).length :=
      Nat.le_trans (List.length_filter_le _ _) hocc
    have hboth : (occBothX x (g1Of G C ω)).length ≤ (g1Of G C ω).length :=
      Nat.le_trans (List.length_filter_le _ _) hocc
    have hH : (hxOf G C ω x).length ≤
        (g1Of G C ω).length + (g1Of G C ω).length * (g1Of G C ω).length +
          (g1Of G C ω).length := by
      have := runLines_length_le (delsOf (R := ratRule) (occX x (g1Of G C ω)))
        (g1Of G C ω ++ resolventsX x (g1Of G C ω))
      rw [length_delsOf, List.length_append] at this
      unfold resolventsX at this
      rw [List.length_map] at this
      unfold hxOf resolventsX; omega
    have h34 := length_lemma34Lines (hxOf G C ω x) C ω x
    have hgg : (g1Of G C ω).length * (g1Of G C ω).length ≤ 4 * (G.length * G.length) := by
      have := Nat.mul_le_mul hg hg
      rw [Nat.mul_mul_mul_comm] at this
      omega
    have hLL : G.length * G.length + 2 * G.length + 2 * n + 1 ≤
        (G.length + n + 1) * (G.length + n + 1) := by
      have h1 : (G.length + n + 1) * (G.length + n + 1) =
          G.length * G.length + 2 * (G.length * n) + 2 * G.length + n * n + 2 * n + 1 := by
        ring
      rw [h1]; omega
    unfold caseBLines deltaLines resolventLines lemma36Lines
    simp only [List.length_append, length_threadAdds, length_delsOf, deltaX, List.length_map]
    unfold resolventsX
    rw [List.length_map]
    omega
  · split
    · simp only [caseALines, List.length_append, length_delsOf, List.length_cons,
        List.length_nil]
      omega
    · simp only [List.length_cons, List.length_nil]
      omega

/-- **Size of the per-step compiler output:** at most `N * (2 * (|G| + N) + certsSize certs + 2)`
with `N ≤ 24 (|G| + n + 1)²` lines. -/
theorem linesSize_prToRatLines {n : Nat} (G : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) :
    linesSize (prToRatLines G C ω certs) ≤
      24 * ((G.length + n + 1) * (G.length + n + 1)) *
        (2 * (G.length + 24 * ((G.length + n + 1) * (G.length + n + 1))) + certsSize certs + 2) := by
  have hN := length_prToRatLines G C ω certs
  have hb := costOK_bound _ _ G (prToRatLines_cost G C ω certs)
  have hls := linesSize_le _ (prToRatLines G C ω certs) hb
  refine Nat.le_trans hls (Nat.mul_le_mul hN ?_)
  have := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hN G.length)
  omega

/-! ## Section 10: The Whole-Proof Compiler `DPR⁻ → DRAT⁻` (Buss–Thapen Theorem 3.3) -/

/-- Compile one `DPR⁻` line against the current `DRAT⁻` clause list `G`. -/
def compileDelLine {n : Nat} (G : CNF n) : DelLine prRule n → List (DelLine ratRule n)
  | .del C => [.del C]
  | .add (.rup C cert) => [.add (.rup C cert)]
  | .add (.pr C ω certs) => prToRatLines G C ω certs

/-- Compile a list of `DPR⁻` lines, threading the current `DRAT⁻` clause list. -/
def compileDelLines {n : Nat} : CNF n → List (DelLine prRule n) → List (DelLine ratRule n)
  | _, [] => []
  | G, d :: ds => compileDelLine G d ++ compileDelLines (runLines G (compileDelLine G d)) ds

/-- Unsatisfiability is invariant under permutation. -/
theorem unsat_of_perm {n : Nat} {G F : CNF n} (h : G.Perm F) (hF : F.Unsatisfiable) :
    G.Unsatisfiable := by
  intro α
  cases hG : G.eval α with
  | false => rfl
  | true =>
      have hF' : F.eval α = true := (CNF.eval_eq_true_iff F α).mpr fun c hc =>
        (CNF.eval_eq_true_iff G α).mp hG c (h.mem_iff.mpr hc)
      rw [hF α] at hF'; cases hF'

/-- **One-line specification:** compiling a valid `DPR⁻` line over a permutation `G` of an
unsatisfiable `F` gives valid `DRAT⁻` lines ending in a permutation of `d.next F`. -/
theorem compileDelLine_spec {n : Nat} {G F : CNF n} (hGF : G.Perm F) (d : DelLine prRule n)
    (hv : d.isValid F = true) (hunsat : F.Unsatisfiable) :
    delLinesValid G (compileDelLine G d) = true ∧
      (runLines G (compileDelLine G d)).Perm (d.next F) := by
  have hmem : ∀ E, E ∈ F ↔ E ∈ G := fun E => hGF.mem_iff.symm
  cases d with
  | del C => exact ⟨rfl, hGF.erase C⟩
  | add l =>
      cases l with
      | rup C cert =>
          refine ⟨?_, hGF.append_right [C]⟩
          simp only [compileDelLine, delLinesValid, DelLine.isValid, Bool.and_true]
          change cert.isValid G C = true
          rw [← rupCert_isValid_congr hmem]; exact hv
      | pr C ω certs =>
          have hv' : PRLine.isValid G (.pr C ω certs) = true := by
            rw [← prLine_isValid_congr hmem]; exact hv
          obtain ⟨h1, h2⟩ := prToRatLines_spec hv' (unsat_of_perm hGF hunsat)
          exact ⟨h1, h2.trans (hGF.append_right [C])⟩

/-- Per-line size bound of the compiler: `1272 (|G| + n + size + 1)⁴`. -/
theorem linesSize_compileDelLine {n : Nat} (G : CNF n) (d : DelLine prRule n) :
    linesSize (compileDelLine G d) ≤ 1272 * (G.length + n + d.size + 1) ^ 4 := by
  have hZ : 1 ≤ (G.length + n + d.size + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hZ1 : G.length + n + d.size + 1 ≤ (G.length + n + d.size + 1) ^ 4 := by
    have h := Nat.pow_le_pow_right (n := G.length + n + d.size + 1) (by omega) (by omega : 1 ≤ 4)
    rwa [Nat.pow_one] at h
  cases d with
  | del C =>
      change linesSize [(DelLine.del C : DelLine ratRule n)] ≤ _
      rw [linesSize_cons]
      change 1 + 0 ≤ _
      omega
  | add l =>
      cases l with
      | rup C cert =>
          change linesSize [(DelLine.add (RATLine.rup C cert) : DelLine ratRule n)] ≤ _
          rw [linesSize_cons]
          change cert.size + 0 ≤ 1272 * (G.length + n + cert.size + 1) ^ 4
          have hZ1' : G.length + n + cert.size + 1 ≤ (G.length + n + cert.size + 1) ^ 4 := hZ1
          omega
      | pr C ω certs =>
          change linesSize (prToRatLines G C ω certs) ≤
            1272 * (G.length + n + (certsSize certs + 1) + 1) ^ 4
          refine Nat.le_trans (linesSize_prToRatLines G C ω certs) ?_
          let Z := G.length + n + (certsSize certs + 1) + 1
          have hW : (G.length + n + 1) * (G.length + n + 1) ≤ Z * Z :=
            Nat.mul_le_mul (by omega) (by omega)
          have hZZ : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z (by omega)
          have hin : 2 * (G.length + 24 * ((G.length + n + 1) * (G.length + n + 1))) +
              certsSize certs + 2 ≤ 53 * (Z * Z) := by
            have : G.length + certsSize certs + 1 ≤ Z := by omega
            omega
          have h4 : Z ^ 4 = Z * Z * (Z * Z) := by ring
          change _ ≤ 1272 * Z ^ 4
          rw [h4]
          calc 24 * ((G.length + n + 1) * (G.length + n + 1)) *
                (2 * (G.length + 24 * ((G.length + n + 1) * (G.length + n + 1))) +
                  certsSize certs + 2)
              ≤ 24 * (Z * Z) * (53 * (Z * Z)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 24 hW) hin
            _ = 1272 * (Z * Z * (Z * Z)) := by ring

/-- Every line of a list is no larger than the list's total size. -/
theorem size_le_linesSize {R : AddRule} {n : Nat} {d : DelLine R n} :
    ∀ {ls : List (DelLine R n)}, d ∈ ls → d.size ≤ linesSize ls
  | [], h => by cases h
  | e :: es, h => by
      rw [linesSize_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (size_le_linesSize h') (Nat.le_add_left _ _)

/-- **Whole-run specification:** validity, final permutation, and the size bound
`|ds| * 1272 (|F| + |ds| + n + Smax + 1)⁴`. -/
theorem compileDelLines_spec {n : Nat} (Smax : Nat) :
    ∀ (ds : List (DelLine prRule n)) (F G : CNF n), G.Perm F → delLinesValid F ds = true →
      (∀ pre d post, ds = pre ++ d :: post → (runLines F pre).Unsatisfiable) →
      (∀ d ∈ ds, d.size ≤ Smax) →
      delLinesValid G (compileDelLines G ds) = true ∧
        (runLines G (compileDelLines G ds)).Perm (runLines F ds) ∧
        linesSize (compileDelLines G ds) ≤
          ds.length * (1272 * (F.length + ds.length + n + Smax + 1) ^ 4)
  | [], _, _, hGF, _, _, _ => ⟨rfl, hGF, Nat.zero_le _⟩
  | d :: ds, F, G, hGF, hv, hun, hsz => by
      simp only [delLinesValid, Bool.and_eq_true] at hv
      have hunF : F.Unsatisfiable := by
        have := hun [] d ds rfl
        exact this
      obtain ⟨h1, h2⟩ := compileDelLine_spec hGF d hv.1 hunF
      have ih := compileDelLines_spec Smax ds (d.next F) (runLines G (compileDelLine G d)) h2 hv.2
        (fun pre e post h => by
          have := hun (d :: pre) e post (by rw [h]; rfl)
          exact this)
        (fun e he => hsz e (List.mem_cons_of_mem _ he))
      have hlenF := delLine_next_length F d
      have hGlen : G.length = F.length := hGF.length_eq
      refine ⟨?_, ?_, ?_⟩
      · simp only [compileDelLines]
        rw [delLinesValid_append, h1, Bool.true_and]
        exact ih.1
      · simp only [compileDelLines]
        rw [runLines_append]
        exact ih.2.1
      · simp only [compileDelLines]
        rw [linesSize_append, List.length_cons]
        have hd := linesSize_compileDelLine G d
        have hds := hsz d List.mem_cons_self
        have hmono1 : (G.length + n + d.size + 1) ^ 4 ≤
            (F.length + (ds.length + 1) + n + Smax + 1) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
        have hmono2 : ((d.next F).length + ds.length + n + Smax + 1) ^ 4 ≤
            (F.length + (ds.length + 1) + n + Smax + 1) ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
        have hrest := Nat.le_trans ih.2.2 (Nat.mul_le_mul_left ds.length
          (Nat.mul_le_mul_left 1272 hmono2))
        have hfirst := Nat.le_trans hd (Nat.mul_le_mul_left 1272 hmono1)
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Every prefix of a deletion refutation leaves an unsatisfiable clause list. -/
theorem unsat_of_prefix {R : AddRule} {n : Nat} {cnf : CNF n} (π : DelProof R cnf) :
    ∀ pre d post, π.lines = pre ++ d :: post → (runLines cnf pre).Unsatisfiable := by
  intro pre d post h
  have hv := π.valid
  rw [h, delLinesValid_append, Bool.and_eq_true] at hv
  refine delProof_sound (R := R) ⟨d :: post, hv.2, List.cons_ne_nil _ _, ?_⟩
  have hl : π.lines.getLast π.nonempty = (d :: post).getLast (List.cons_ne_nil _ _) := by
    have hne : pre ++ d :: post ≠ [] := by rw [← h]; exact π.nonempty
    have := List.getLast_append_of_ne_nil (l := pre) hne (List.cons_ne_nil d post)
    rw [← this]
    congr 1
  rw [← hl]
  exact π.last_nil

/-- The final clause list of a deletion refutation contains the empty clause. -/
theorem nil_mem_runLines {R : AddRule} {n : Nat} {cnf : CNF n} (π : DelProof R cnf) :
    ([] : Clause n) ∈ runLines cnf π.lines := by
  have hsplit := List.dropLast_append_getLast π.nonempty
  have hlast := π.last_nil
  rw [← hsplit, runLines_append]
  revert hlast
  generalize π.lines.getLast π.nonempty = d
  intro hlast
  cases d with
  | del C => cases hlast
  | add l =>
      have hnil : R.clause l = [] := of_decide_eq_true hlast
      change [] ∈ runLines cnf π.lines.dropLast ++ [R.clause l]
      rw [hnil]
      exact List.mem_append_right _ List.mem_cons_self

/-- Lines of the compiled `DRAT⁻` refutation (the compiled run plus a final empty clause). -/
def dprToDratLines {n : Nat} {cnf : CNF n} (π : DPRNoNewVarsProof cnf) :
    List (DelLine ratRule n) :=
  compileDelLines cnf π.lines ++ [.add (.rup [] (subsumeCert [] []))]

/-- **Buss–Thapen Theorem 3.3 (compiler):** every `DPR⁻` refutation compiles into a `DRAT⁻`
refutation of the same CNF over the same variables `Fin n`. -/
def dprToDrat {n : Nat} {cnf : CNF n} (π : DPRNoNewVarsProof cnf) : DRATNoNewVarsProof cnf where
  lines := dprToDratLines π
  valid := by
    have hs := compileDelLines_spec π.size π.lines cnf cnf (List.Perm.refl _) π.valid
      (unsat_of_prefix π) (fun d hd => size_le_linesSize hd)
    unfold dprToDratLines
    rw [delLinesValid_append, hs.1, Bool.true_and]
    simp only [delLinesValid, DelLine.isValid, Bool.and_true]
    exact subsumeCert_valid (CD := ([] : Clause n)) (E := [])
      (hs.2.1.mem_iff.mpr (nil_mem_runLines π)) (fun l hl => by cases hl)
  nonempty := by
    unfold dprToDratLines
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  last_nil := by
    unfold dprToDratLines
    rw [List.getLast_concat]
    rfl

/-- **Size of the compiled refutation:** at most
`|π.lines| * 1272 (|cnf| + |π.lines| + n + π.size + 1)⁴ + 2`. -/
theorem dprToDrat_size {n : Nat} {cnf : CNF n} (π : DPRNoNewVarsProof cnf) :
    (dprToDrat π).size ≤
      π.lines.length * (1272 * (cnf.length + π.lines.length + n + π.size + 1) ^ 4) + 2 := by
  have hs := compileDelLines_spec π.size π.lines cnf cnf (List.Perm.refl _) π.valid
    (unsat_of_prefix π) (fun d hd => size_le_linesSize hd)
  change linesSize (dprToDratLines π) ≤ _
  unfold dprToDratLines
  rw [linesSize_append, linesSize_cons]
  have h2 := subsumeCert_size_le ([] : Clause n) []
  change _ + ((subsumeCert [] []).size + linesSize ([] : List (DelLine ratRule n))) ≤ _
  change _ + ((subsumeCert [] []).size + 0) ≤ _
  have := hs.2.2
  omega

end PNP.BussThapen
