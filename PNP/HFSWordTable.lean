import PNP.WordNormalization
import PNP.FreshBlock
import PNP.ClockedDiagonal

/-! Computable HFS word/table encoders, malformed-safe bounded table membership,
tuple-bounded Δ₀ primitive-recursiveness wrappers, and the length-monotone
dyadic bijection between binary words and naturals (with IΣ₁ PR representation). -/
namespace PNP.HFSWordTable
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization

section ClassicalDecide
open scoped Classical
noncomputable def decideDelta0₁ (φ : 𝚺ᴬ₀.Semisentence 1) (x : Nat) : Bool :=
  decide (φ.val.Evalb ![x])
noncomputable def decideDelta0₂ (φ : 𝚺ᴬ₀.Semisentence 2) (p : Nat × Nat) : Bool :=
  decide (φ.val.Evalb ![p.1, p.2])
noncomputable def decideDelta0₃ (φ : 𝚺ᴬ₀.Semisentence 3) (p : Nat × (Nat × Nat)) : Bool :=
  decide (φ.val.Evalb ![p.1, p.2.1, p.2.2])
end ClassicalDecide

@[simp] theorem decideDelta0₁_eq_true (φ : 𝚺ᴬ₀.Semisentence 1) (x : Nat) :
    decideDelta0₁ φ x = true ↔ φ.val.Evalb ![x] := by simp [decideDelta0₁]
@[simp] theorem decideDelta0₂_eq_true (φ : 𝚺ᴬ₀.Semisentence 2) (p : Nat × Nat) :
    decideDelta0₂ φ p = true ↔ φ.val.Evalb ![p.1, p.2] := by simp [decideDelta0₂]
@[simp] theorem decideDelta0₃_eq_true (φ : 𝚺ᴬ₀.Semisentence 3) (p : Nat × (Nat × Nat)) :
    decideDelta0₃ φ p = true ↔ φ.val.Evalb ![p.1, p.2.1, p.2.2] := by simp [decideDelta0₃]

section PrimrecNat
open Primrec

private theorem primrec_decide_delta0_aux {α : Type*} [Primcodable α] {k : Nat} (φ : 𝚺ᴬ₀.Semisentence k)
    {v : α → List.Vector Nat k} (hv : Primrec v) {f : α → Bool} (hf : ∀ a, f a = true ↔ φ.val.Evalb (v a).get) : Primrec f := by
  classical
  exact ((delta0_primrec Empty.elim φ.sigma_prop).comp hv).decide.of_eq fun a =>
    Bool.eq_iff_iff.mpr <| by simpa [Semiformula.Evalb] using (hf a).symm

theorem primrec_decide_delta0₁ (φ : 𝚺ᴬ₀.Semisentence 1) : Primrec (decideDelta0₁ φ) :=
  primrec_decide_delta0_aux φ (vector_cons.comp Primrec.id (const .nil)) fun _ => by simp [decideDelta0₁, List.Vector.cons_get]

theorem primrec_decide_delta0₂ (φ : 𝚺ᴬ₀.Semisentence 2) : Primrec (decideDelta0₂ φ) :=
  primrec_decide_delta0_aux φ (vector_cons.comp fst (vector_cons.comp snd (const .nil))) fun _ => by simp [decideDelta0₂, List.Vector.cons_get]

theorem primrec_decide_delta0₃ (φ : 𝚺ᴬ₀.Semisentence 3) : Primrec (decideDelta0₃ φ) :=
  primrec_decide_delta0_aux φ (vector_cons.comp fst (vector_cons.comp (fst.comp snd)
    (vector_cons.comp (snd.comp snd) (const .nil)))) fun _ => by simp [decideDelta0₃, List.Vector.cons_get]

def hfsInsertNat (r s : Nat) : Nat := if s.testBit r then s else s + 2 ^ r

theorem hfsInsertNat_primrec : Primrec₂ hfsInsertNat :=
  (cond (FreshBlock.testBit_primrec.comp snd fst) snd
    (nat_add.comp snd (ClockedDiagonal.pow_primrec.comp (const 2) fst))).of_eq
    fun _ => by simp [hfsInsertNat, Bool.cond_eq_ite]

theorem hfsInsertNat_eq_insert (r s : Nat) : hfsInsertNat r s = (insert r s : Nat) := by
  rw [hfsInsertNat, nat_insert_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : s / 2 ^ r % 2 = 1 <;> simp [h]

def hfsSeqConsNat (s l x : Nat) : Nat := hfsInsertNat (Nat.pair l x) s

theorem hfsSeqConsNat_primrec : Primrec (fun v : Nat × (Nat × Nat) => hfsSeqConsNat v.1 v.2.1 v.2.2) :=
  hfsInsertNat_primrec.comp (Primrec.encode.comp snd) fst

theorem hfsSeqConsNat_eq_seqCons {s l x : Nat} (hl : l = (lh s : Nat)) :
    hfsSeqConsNat s l x = (s ⁀' x : Nat) := by
  subst hl; rw [hfsSeqConsNat, hfsInsertNat_eq_insert, seqCons, nat_pair_eq]

def encodeSeqNat (xs : List Nat) : Nat :=
  (xs.foldl (fun sl x => (hfsSeqConsNat sl.1 sl.2 x, sl.2 + 1)) (0, 0)).1

theorem encodeSeqNat_primrec : Primrec encodeSeqNat :=
  fst.comp <| list_foldl Primrec.id (const (0, 0)) <| to₂ <|
    (hfsSeqConsNat_primrec.comp ((fst.comp (fst.comp snd)).pair
      ((snd.comp (fst.comp snd)).pair (snd.comp snd)))).pair (succ.comp (snd.comp (fst.comp snd)))

end PrimrecNat

private theorem lh_zero_nat : (lh (0 : Nat) : Nat) = 0 := by simpa [emptyset_def] using (lh_empty (V := Nat))

private theorem encodeSeqNat_eq_foldl (xs : List Nat) :
    encodeSeqNat xs = xs.foldl (fun t x => (t ⁀' x : Nat)) 0 := by
  suffices ∀ (s : Nat) (ys : List Nat), Seq s →
      ys.foldl (fun sl x => (hfsSeqConsNat sl.1 sl.2 x, sl.2 + 1)) (s, lh s) =
        (ys.foldl (fun t x => (t ⁀' x : Nat)) s, (lh s : Nat) + ys.length) by
    simpa [encodeSeqNat, lh_zero_nat] using congrArg Prod.fst (this 0 xs sequence_zero)
  intro s ys hs; induction ys generalizing s with
  | nil => simp
  | cons x ys ih =>
      have hl' : (lh (s ⁀' x : Nat) : Nat) = (lh s : Nat) + 1 := hs.lh_seqCons x
      simp only [List.foldl_cons, hfsSeqConsNat_eq_seqCons rfl, ← hl', List.length_cons]
      rw [ih (s ⁀' x) (hs.seqCons x)]; exact Prod.ext rfl (by omega)

private theorem encodeSeqNat_spec (xs : List Nat) :
    Seq (encodeSeqNat xs : Nat) ∧ (lh (encodeSeqNat xs : Nat) : Nat) = xs.length ∧
      ∀ (j : Nat) (hj : j < xs.length), (znth (encodeSeqNat xs : Nat) j : Nat) = xs[j] := by
  rw [encodeSeqNat_eq_foldl]
  suffices ∀ (s : Nat) (ys : List Nat), Seq s →
      let r := ys.foldl (fun t x => (t ⁀' x : Nat)) s
      Seq r ∧ (lh r : Nat) = (lh s : Nat) + ys.length ∧ (∀ i < (lh s : Nat), znth r i = znth s i) ∧
        ∀ (j : Nat) (hj : j < ys.length), znth r ((lh s : Nat) + j) = ys[j] by
    obtain ⟨h1, h2, _, h4⟩ := this 0 xs sequence_zero
    exact ⟨h1, by simpa [lh_zero_nat] using h2, fun j hj => by simpa [lh_zero_nat] using h4 j hj⟩
  intro s ys hs; induction ys generalizing s with
  | nil => exact ⟨hs, by simp, fun _ _ => rfl, fun _ hj => by simp at hj⟩
  | cons x ys ih =>
      have hl' : (lh (s ⁀' x : Nat) : Nat) = (lh s : Nat) + 1 := hs.lh_seqCons x
      obtain ⟨hseq, hlh, hold, hnew⟩ := ih (s ⁀' x) (hs.seqCons x)
      refine ⟨hseq, by simp only [List.foldl_cons, List.length_cons, hlh, hl', Nat.add_assoc, Nat.add_comm 1], ?_, ?_⟩
      · intro i hi; simp only [List.foldl_cons]; rw [hold i (hl'.symm ▸ Nat.lt_succ_of_lt hi), znth_append_old hs hi]
      · intro j hj; simp only [List.foldl_cons]
        cases j with
        | zero => simpa using (hold (lh s) (hl'.symm ▸ Nat.lt_succ_self _)).trans (znth_append_last hs x)
        | succ j => simpa [hl', Nat.add_assoc, Nat.add_comm 1 j] using hnew j (by simpa using hj)

def encodeWordNat (xs : List Bool) : Nat := encodeSeqNat (xs.map fun b => if b then 1 else 0)

theorem encodeWordNat_primrec : Primrec encodeWordNat :=
  encodeSeqNat_primrec.comp <| Primrec.list_map Primrec.id <|
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)).to₂

theorem encodeWordNat_eq (xs : List Bool) : encodeWordNat xs = encodeWord (V := Nat) xs := by
  simp [encodeWordNat, encodeSeqNat_eq_foldl, encodeWord, encodeFrom, List.foldl_map]

theorem znth_encodeWordNat (xs : List Bool) {i : Nat} (hi : i < xs.length) :
    (znth (encodeWordNat xs : Nat) i : Nat) = if xs[i] then 1 else 0 := by
  have h := (encodeSeqNat_spec (xs.map fun b => if b then 1 else 0)).2.2 i (by simpa)
  simpa [encodeWordNat, List.getElem_map] using h

theorem encodeWordNat_injective : Function.Injective encodeWordNat := by
  intro xs ys h
  have hl : xs.length = ys.length := by
    simpa [encodeWordNat_eq, encodeWord_length] using congrArg (lh (V := Nat)) h
  refine List.ext_getElem hl fun i hix hiy => ?_
  have hz := congrArg (fun s : Nat => znth s i) h
  rw [znth_encodeWordNat xs hix, znth_encodeWordNat ys hiy] at hz
  cases h1 : xs[i] <;> cases h2 : ys[i] <;> simp_all

def encodeTableNat (S : List (List Bool)) : Nat := encodeSeqNat (S.map encodeWordNat)

theorem encodeTableNat_primrec : Primrec encodeTableNat :=
  encodeSeqNat_primrec.comp (Primrec.list_map Primrec.id (encodeWordNat_primrec.comp Primrec.snd).to₂)

theorem encodeTableNat_seq (S : List (List Bool)) : Seq (encodeTableNat S : Nat) :=
  (encodeSeqNat_spec (S.map encodeWordNat)).1

@[simp] theorem lh_encodeTableNat (S : List (List Bool)) :
    (lh (encodeTableNat S : Nat) : Nat) = S.length := by
  simpa [encodeTableNat] using (encodeSeqNat_spec (S.map encodeWordNat)).2.1

@[simp] theorem znth_encodeTableNat (S : List (List Bool)) {i : Nat} (hi : i < S.length) :
    (znth (encodeTableNat S : Nat) i : Nat) = encodeWordNat S[i] := by
  have h := (encodeSeqNat_spec (S.map encodeWordNat)).2.2 i (by simpa)
  simpa [encodeTableNat, List.getElem_map] using h

@[simp] theorem encodeTableNat_nil : encodeTableNat [] = 0 := rfl

theorem encodeTableNat_snoc (S : List (List Bool)) (w : List Bool) :
    encodeTableNat (S ++ [w]) = (encodeTableNat S ⁀' encodeWordNat w : Nat) := by
  simp [encodeTableNat, encodeSeqNat_eq_foldl, List.foldl_append]

section TableMembership
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def TableMem (e x : V) : Prop := Seq e ∧ ∃ i < lh e, znth e i = norm x

def tableMemDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “e x. :Seq e ∧ ∃ l <⁺ 2 * e, !lhDef l e ∧ ∃ i < l, ∃ y <⁺ x, !normDef y x ∧ !znthDef y e i”

@[simp] theorem tableMemDef_eval (e x : V) : tableMemDef.val.Evalb ![e, x] ↔ TableMem e x := by
  simp [tableMemDef, TableMem]
  exact fun _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => h.2, fun h => ⟨h.symm ▸ norm_le x, h⟩⟩

instance tableMem_defined : 𝚺ᴬ₀-Relation[V] TableMem via tableMemDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact tableMemDef_eval _ _
instance tableMem_definable : 𝚺ᴬ₀-Relation[V] TableMem := tableMem_defined.to_definable

@[simp] theorem encodeWordNat_cast (xs : List Bool) :
    ((encodeWordNat xs : Nat) : V) = encodeWord (V := V) xs := by
  rw [encodeWordNat_eq]
  suffices ∀ (s : Nat) (ys : List Bool), ((encodeFrom s ys : Nat) : V) = encodeFrom (s : V) ys by
    simpa [encodeWord] using this 0 xs
  intro s ys; induction ys generalizing s with
  | nil => rfl
  | cons b ys ih =>
      change ((encodeFrom (s ⁀' if b then 1 else 0) ys : Nat) : V) =
        encodeFrom ((s : V) ⁀' if b then 1 else 0) ys
      rw [ih, seqCons_absolute]; cases b <;> simp

theorem tableMem_encodeTableNat (S : List (List Bool)) (x : V) :
    TableMem (V := V) (encodeTableNat S : V) x ↔ ∃ w ∈ S, norm x = encodeWord (V := V) w := by
  have hseq : Seq ((encodeTableNat S : Nat) : V) :=
    (Defined.sigmaZero_absolute V seq_defined seq_defined ![encodeTableNat S]).mp (encodeTableNat_seq S)
  have hlh : lh ((encodeTableNat S : Nat) : V) = (S.length : V) := by
    simpa [lh_encodeTableNat] using
      (DefinedFunction.sigmaZero_absolute_func V lh_defined lh_defined ![encodeTableNat S]).symm
  have hz (j : Nat) (hj : j < S.length) : znth ((encodeTableNat S : Nat) : V) (j : V) = encodeWord (V := V) S[j] := by
    simpa [znth_encodeTableNat S hj] using
      (DefinedFunction.sigmaZero_absolute_func V znth_defined znth_defined ![encodeTableNat S, j]).symm
  simp only [TableMem, hseq, hlh, true_and]; constructor
  · rintro ⟨i, hi, hzi⟩
    obtain ⟨j, rfl⟩ := lt_numeral_iff.mp (by simpa [numeral_eq_natCast] using hi : i < ORingStructure.numeral S.length)
    exact ⟨S[j], List.getElem_mem j.isLt, (by simpa [numeral_eq_natCast, hz j.val j.isLt] using hzi : encodeWord S[j] = norm x).symm⟩
  · rintro ⟨w, hw, hnorm⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨(j : V), by exact_mod_cast hj, (hz j hj).trans hnorm.symm⟩

theorem tableMem_reserved_prefix {S : List (List Bool)}
    (hS : ∀ w ∈ S, ∃ z, w = true :: z) {y : V}
    (hy : Word y) (hmem : TableMem (V := V) (encodeTableNat S : V) y) :
    0 < lh y ∧ znth y 0 = 1 := by
  obtain ⟨w, hw, heq⟩ := (tableMem_encodeTableNat S y).mp hmem
  obtain ⟨z, rfl⟩ := hS w hw
  obtain rfl : y = ((encodeWordNat (true :: z) : Nat) : V) := by simpa [norm_of_word hy] using heq
  have hl : lh ((encodeWordNat (true :: z) : Nat) : V) = ((z.length + 1 : Nat) : V) := by
    simpa using encodeWord_length (V := V) (true :: z)
  have hz0 : znth ((encodeWordNat (true :: z) : Nat) : V) 0 = 1 := by
    simpa [znth_encodeWordNat (true :: z) (Nat.zero_lt_succ _)] using
      (DefinedFunction.sigmaZero_absolute_func V znth_defined znth_defined ![encodeWordNat (true :: z), 0]).symm
  exact ⟨by rw [hl]; exact_mod_cast Nat.zero_lt_succ z.length, hz0⟩

end TableMembership

private theorem nat_testBit_iff_mem (u e : Nat) : e.testBit u = true ↔ (u : Nat) ∈ (e : Nat) := by
  rw [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

def isSeqNat (e : Nat) : Bool :=
  (List.range (e + 1)).any fun l =>
    encodeSeqNat ((List.range l).map fun i =>
      ((List.range e).find? fun y => e.testBit (Nat.pair i y)).getD 0) == e

def tableMemNat (e : Nat) (w : List Bool) : Bool :=
  isSeqNat e && (List.range e).any fun i => e.testBit (Nat.pair i (encodeWordNat w))

theorem isSeqNat_iff (e : Nat) : isSeqNat e = true ↔ Seq (e : Nat) := by
  simp only [isSeqNat, List.any_eq_true, List.mem_range, beq_iff_eq, Nat.lt_succ_iff]
  refine ⟨fun ⟨_, _, heq⟩ => heq ▸ (encodeSeqNat_spec _).1, fun hs => ⟨lh (e : Nat), ?_, ?_⟩⟩
  · cases hl : (lh (e : Nat) : Nat) with
    | zero => exact Nat.zero_le _
    | succ k => obtain ⟨_, hy⟩ := hs.exists (hl.symm ▸ Nat.lt_add_one k); exact Nat.succ_le_of_lt (lt_of_mem_dom hy)
  · let xs := (List.range (lh (e : Nat))).map fun i =>
      ((List.range e).find? fun y => e.testBit (Nat.pair i y)).getD 0
    obtain ⟨hseq, hlh, hznth⟩ := encodeSeqNat_spec xs
    apply hseq.lh_ext hs (by simpa [xs] using hlh); intro i a b ha hb
    have hi : i < (lh (e : Nat) : Nat) := hs.lt_lh_of_mem hb
    have hf : ((List.range e).find? fun y => e.testBit (Nat.pair i y)) = some (znth e i) := by
      rcases hfind : (List.range e).find? (fun y => e.testBit (Nat.pair i y)) with _ | y
      · have hm := hs.znth hi
        exact False.elim <| List.find?_eq_none.mp hfind (znth e i)
          (List.mem_range.mpr (lt_of_mem_rng hm))
          ((nat_testBit_iff_mem _ _).mpr (by simpa [nat_pair_eq] using hm))
      · have hy := (nat_testBit_iff_mem _ _).mp
          (List.find?_some (p := fun y => e.testBit (Nat.pair i y)) hfind)
        exact congrArg some (hs.znth_eq_of_mem (by simpa [nat_pair_eq] using hy)).symm
    have ha' := (hseq.znth_eq_of_mem ha).symm.trans (hznth i (by simpa [xs] using hi))
    simpa [xs, hf, hs.znth_eq_of_mem hb, List.getElem_map] using ha'

theorem tableMemNat_iff (e : Nat) (w : List Bool) :
    tableMemNat e w = true ↔ TableMem (V := Nat) e (encodeWordNat w) := by
  have hnorm : norm (encodeWordNat w : Nat) = encodeWordNat w := by
    rw [encodeWordNat_eq]; exact norm_encodeWord w
  simp only [tableMemNat, Bool.and_eq_true, isSeqNat_iff, List.any_eq_true, List.mem_range,
    nat_testBit_iff_mem, TableMem, hnorm]
  refine and_congr_right fun hs => ⟨fun ⟨i, _, hi⟩ => ?_, fun ⟨i, hi, hzi⟩ => ?_⟩
  · rw [← nat_pair_eq] at hi; exact ⟨i, hs.lt_lh_of_mem hi, hs.znth_eq_of_mem hi⟩
  · have hm := hzi ▸ hs.znth hi; exact ⟨i, lt_of_mem_dom hm, by rwa [← nat_pair_eq]⟩

theorem tableMemNat_primrec : Primrec₂ tableMemNat :=
  ((primrec_decide_delta0₂ tableMemDef).comp
    (Primrec.fst.pair (encodeWordNat_primrec.comp Primrec.snd))).of_eq
    fun ⟨e, w⟩ => Bool.eq_iff_iff.mpr <|
      (decideDelta0₂_eq_true tableMemDef (e, encodeWordNat w)).trans <|
        (tableMemDef_eval (V := Nat) e (encodeWordNat w)).trans (tableMemNat_iff e w).symm

@[simp] theorem tableMemNat_encodeTableNat (S : List (List Bool)) (w : List Bool) :
    tableMemNat (encodeTableNat S) w = decide (w ∈ S) := by
  apply Bool.eq_iff_iff.mpr
  have htab := tableMem_encodeTableNat (V := Nat) S (encodeWordNat w)
  simp only [natCast_nat] at htab
  rw [tableMemNat_iff, htab, encodeWordNat_eq, norm_encodeWord, decide_eq_true_eq]
  exact ⟨fun ⟨u, hu, heq⟩ => encodeWordNat_injective (by simpa [encodeWordNat_eq] using heq) ▸ hu,
    fun hw => ⟨w, hw, rfl⟩⟩

def wordRank : List Bool → Nat
  | [] => 0
  | b :: xs => 2 * wordRank xs + if b then 2 else 1

private def unrankStep (p : Nat × List Bool) : Nat × List Bool :=
  if p.1 = 0 then p else ((p.1 - 1) / 2, (((p.1 - 1) % 2) == 1) :: p.2)

def wordUnrank (r : Nat) : List Bool := (unrankStep^[r] (r, [])).2.reverse

section PrimrecRank
open Primrec
theorem wordRank_primrec : Primrec wordRank := by
  refine (list_foldr Primrec.id (const 0) <| to₂ <| nat_add.comp (nat_mul.comp (const 2) (snd.comp snd))
    (ite (Primrec.eq.comp (fst.comp snd) (const true)) (const 2) (const 1))).of_eq fun xs => ?_
  induction xs with | nil => rfl | cons b xs ih => simpa only [id_eq, List.foldr_cons, wordRank] using congrArg (fun n => 2 * n + if b then 2 else 1) ih

theorem wordUnrank_primrec : Primrec wordUnrank := by
  have hpred : Primrec (fun p : Nat × List Bool => p.1 - 1) := nat_sub.comp fst (const 1)
  have hbit : Primrec (fun p : Nat × List Bool => ((p.1 - 1) % 2) == 1) :=
    (Primrec.eq.comp (nat_mod.comp hpred (const 2)) (const 1)).decide.of_eq fun _ => Bool.eq_iff_iff.mpr (by simp)
  exact list_reverse.comp <| snd.comp <| nat_iterate Primrec.id (Primrec.id.pair (const []))
    ((ite (Primrec.eq.comp fst (const 0)) Primrec.id ((nat_div.comp hpred (const 2)).pair (list_cons.comp hbit snd))).comp snd).to₂
end PrimrecRank

private theorem wordRank_snoc (xs : List Bool) (b : Bool) :
    wordRank (xs ++ [b]) = 2 ^ xs.length * (if b then 2 else 1) + wordRank xs := by
  induction xs with
  | nil => cases b <;> simp [wordRank]
  | cons a xs ih =>
      simp only [List.cons_append, List.length_cons, wordRank, Nat.pow_succ]
      rw [ih, Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ xs.length)]

theorem wordRank_injective : Function.Injective wordRank := by
  intro xs ys h; induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons b _ => cases b <;> simp [wordRank] at h
  | cons a xs ih =>
      cases ys with
      | nil => cases a <;> simp [wordRank] at h
      | cons b ys =>
          cases a <;> cases b <;> simp only [wordRank, ↓reduceIte, Bool.false_eq_true] at h
          · exact congrArg (false :: ·) (ih (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel h)))
          · omega
          · omega
          · exact congrArg (true :: ·) (ih (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel h)))

@[simp] theorem wordUnrank_zero : wordUnrank 0 = [] := rfl

private theorem unrank_div_mod {m : Nat} (hm : m ≠ 0) :
    2 * ((m - 1) / 2) + (if ((m - 1) % 2 == 1) then 2 else 1) = m := by
  have hdm := Nat.div_add_mod (m - 1) 2
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
  rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h <;> rw [h] at hdm ⊢
  · rw [Nat.add_zero] at hdm; exact (congrArg (· + 1) hdm).trans hm1
  · exact (Nat.add_assoc _ 1 1).symm.trans ((congrArg (· + 1) hdm).trans hm1)

@[simp] theorem wordRank_wordUnrank (r : Nat) : wordRank (wordUnrank r) = r := by
  suffices ∀ k, let p := unrankStep^[k] (r, [])
      p.1 ≤ r - k ∧ 2 ^ p.2.length * p.1 + wordRank p.2.reverse = r by
    obtain ⟨h0, heq⟩ := this r
    have hp0 : (unrankStep^[r] (r, [])).1 = 0 := Nat.eq_zero_of_le_zero (Nat.sub_self r ▸ h0)
    simpa [wordUnrank, hp0] using heq
  intro k; induction k with
  | zero => simp [wordRank]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set p := unrankStep^[k] (r, [])
      obtain ⟨hle, heq⟩ := ih
      by_cases hp : p.1 = 0
      · simp [unrankStep, hp]; simpa [hp] using heq
      · simp only [unrankStep, hp, ↓reduceIte, List.length_cons, List.reverse_cons,
          wordRank_snoc, List.length_reverse, Nat.pow_succ]
        refine ⟨Nat.le_trans (Nat.div_le_self _ 2) (Nat.sub_sub r k 1 ▸ Nat.sub_le_sub_right hle 1), ?_⟩
        rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, unrank_div_mod hp, heq]

@[simp] theorem wordUnrank_wordRank (xs : List Bool) : wordUnrank (wordRank xs) = xs :=
  wordRank_injective (wordRank_wordUnrank (wordRank xs))

def wordRankEquiv : List Bool ≃ Nat := ⟨wordRank, wordUnrank, wordUnrank_wordRank, wordRank_wordUnrank⟩

theorem wordRank_bounds (xs : List Bool) :
    2 ^ xs.length ≤ wordRank xs + 1 ∧ wordRank xs + 1 < 2 ^ (xs.length + 1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
      have hlo : 2 ^ xs.length * 2 ≤ 2 * wordRank xs + 2 := Nat.mul_comm 2 _ ▸ Nat.mul_succ 2 _ ▸ Nat.mul_le_mul_left 2 ih.1
      have hhi : 2 * wordRank xs + 3 < 2 ^ (xs.length + 1) * 2 := by
        rw [Nat.mul_comm _ 2]; exact Nat.lt_of_succ_le (by simpa [Nat.mul_add, Nat.add_assoc] using Nat.mul_le_mul_left 2 ih.2)
      simp only [List.length_cons, wordRank, Nat.pow_succ]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact ⟨hlo, Nat.lt_trans (Nat.lt_succ_self _) hhi⟩
      · exact ⟨Nat.le_succ_of_le hlo, hhi⟩

theorem wordRank_lt_of_length_lt {q y : List Bool} (h : q.length < y.length) :
    wordRank q < wordRank y :=
  Nat.lt_of_succ_lt_succ <| Nat.lt_of_lt_of_le (wordRank_bounds q).2 <|
    Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two h) (wordRank_bounds y).1

theorem length_le_of_wordRank_le {x y : List Bool} (h : wordRank x ≤ wordRank y) :
    x.length ≤ y.length := by
  by_contra hlt; exact Nat.not_lt.mpr h (wordRank_lt_of_length_lt (Nat.lt_of_not_ge hlt))

section ArithmeticDyadicRank
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def wordRankBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z y. z = 0”
  succ := .mkSigma “u z i y. ∃ p b, !expDef p i ∧ !znthDef b y i ∧ u = p * (b + 1) + z”

noncomputable def wordRankConstruction : PR.Construction V wordRankBlueprint where
  zero := fun _ => 0
  succ := fun v i z => Exp.exp i * (znth (v 0) i + 1) + z
  zero_defined := .mk fun _ => by simp [wordRankBlueprint]
  succ_defined := .mk fun _ => by simp [wordRankBlueprint]

noncomputable def wordRankPrefix (y k : V) : V := wordRankConstruction.result ![y] k
def wordRankPrefixDef : 𝚺ᴬ₁.Semisentence 3 := wordRankBlueprint.resultDef
instance wordRankPrefix_defined : 𝚺ᴬ₁-Function₂[V] (fun k y => wordRankPrefix y k) via wordRankPrefixDef :=
  .mk fun _ => by simp [wordRankPrefixDef, wordRankConstruction.result_defined_iff]; rfl
def wordRankPrefixOrderedDef : 𝚺ᴬ₁.Semisentence 3 := wordRankPrefixDef.rew (Rew.subst ![#0, #2, #1])
instance wordRankPrefix_ordered_defined : 𝚺ᴬ₁-Function₂[V] wordRankPrefix via wordRankPrefixOrderedDef :=
  .mk fun _ => by simp [wordRankPrefixOrderedDef]
instance wordRankPrefix_definable : 𝚺ᴬ₁-Function₂[V] wordRankPrefix :=
  wordRankPrefix_ordered_defined.to_definable

noncomputable def wordRankHFS (x : V) : V := wordRankPrefix (norm x) (WordNormalization.length x)
def wordRankHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r x. ∃ y l, !normDef y x ∧ !WordNormalization.lengthDef l x ∧ !wordRankPrefixDef r l y”
@[simp] theorem wordRankHFSDef_eval (r x : V) : wordRankHFSDef.val.Evalb ![r, x] ↔ r = wordRankHFS x := by
  simp [wordRankHFSDef, wordRankHFS]
instance wordRankHFS_defined : 𝚺ᴬ₁-Function₁[V] wordRankHFS via wordRankHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact wordRankHFSDef_eval _ _
instance wordRankHFS_definable : 𝚺ᴬ₁-Function₁[V] wordRankHFS := wordRankHFS_defined.to_definable

def wordUnrankBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z r. !pairDef z 0 r”
  succ := .mkSigma “u z i r. ∃ s c, !pi₁Def s z ∧ !pi₂Def c z ∧
    ((c = 0 ∧ u = z) ∨ (c ≠ 0 ∧ ∃ c1 b c' s', !subDef c1 c 1 ∧ !remDef b c1 2 ∧ !divDef c' c1 2 ∧
      !seqConsDef s' s b ∧ !pairDef u s' c'))”

noncomputable def wordUnrankStep (z : V) : V :=
  if π₂ z = 0 then z else ⟪π₁ z ⁀' ((π₂ z - 1) % 2), (π₂ z - 1) / 2⟫

noncomputable def wordUnrankConstruction : PR.Construction V wordUnrankBlueprint where
  zero := fun v => ⟪0, v 0⟫
  succ := fun _ _ z => wordUnrankStep z
  zero_defined := .mk fun _ => by simp [wordUnrankBlueprint]
  succ_defined := .mk fun v => by simp [wordUnrankBlueprint, wordUnrankStep]; by_cases hc : π₂ (v 1) = 0 <;> simp [hc]

noncomputable def wordUnrankIter (r t : V) : V := wordUnrankConstruction.result ![r] t
noncomputable def wordUnrankHFS (r : V) : V := π₁ (wordUnrankIter r r)
def wordUnrankIterDef : 𝚺ᴬ₁.Semisentence 3 := wordUnrankBlueprint.resultDef
instance wordUnrankIter_defined : 𝚺ᴬ₁-Function₂[V] (fun t r => wordUnrankIter r t) via wordUnrankIterDef :=
  .mk fun _ => by simp [wordUnrankIterDef, wordUnrankConstruction.result_defined_iff]; rfl
def wordUnrankIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := wordUnrankIterDef.rew (Rew.subst ![#0, #2, #1])
instance wordUnrankIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] wordUnrankIter via wordUnrankIterOrderedDef :=
  .mk fun _ => by simp [wordUnrankIterOrderedDef]
instance wordUnrankIter_definable : 𝚺ᴬ₁-Function₂[V] wordUnrankIter :=
  wordUnrankIter_ordered_defined.to_definable

def wordUnrankHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “w r. ∃ z, !wordUnrankIterDef z r r ∧ !pi₁Def w z”
@[simp] theorem wordUnrankHFSDef_eval (w r : V) : wordUnrankHFSDef.val.Evalb ![w, r] ↔ w = wordUnrankHFS r := by
  simp [wordUnrankHFSDef, wordUnrankHFS]
instance wordUnrankHFS_defined : 𝚺ᴬ₁-Function₁[V] wordUnrankHFS via wordUnrankHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact wordUnrankHFSDef_eval _ _
instance wordUnrankHFS_definable : 𝚺ᴬ₁-Function₁[V] wordUnrankHFS := wordUnrankHFS_defined.to_definable

@[simp] theorem wordRankPrefix_zero (y : V) : wordRankPrefix y 0 = 0 := by
  simp [wordRankPrefix, wordRankConstruction]
@[simp] theorem wordRankPrefix_succ (y k : V) :
    wordRankPrefix y (k + 1) = Exp.exp k * (znth y k + 1) + wordRankPrefix y k := by
  simp [wordRankPrefix, wordRankConstruction]

theorem wordRankHFS_seqCons {s b : V} (hs : Word s) (hb : b < 2) :
    wordRankHFS (s ⁀' b) = Exp.exp (lh s) * (b + 1) + wordRankHFS s := by
  have hw' := hs.append hb
  have happ : ∀ k, k ≤ lh s → wordRankPrefix (s ⁀' b) k = wordRankPrefix s k := by
    intro k; induction k using ISigma1.pi1_succ_induction
    · definability
    case zero => simp
    case succ k ih =>
      intro hk; have hlt := lt_of_lt_of_le (lt_add_one k) hk
      rw [wordRankPrefix_succ, wordRankPrefix_succ, znth_append_old hs.1 hlt, ih (le_of_lt hlt)]
  simp only [wordRankHFS, norm_of_word hs, norm_of_word hw', length_of_word hs, length_of_word hw']
  rw [hs.1.lh_seqCons, wordRankPrefix_succ, znth_append_last hs.1, happ (lh s) (le_refl _)]

private theorem wordRankPrefix_bounds {y : V} (hy : Word y) : ∀ k, k ≤ lh y →
    Exp.exp k ≤ wordRankPrefix y k + 1 ∧ wordRankPrefix y k + 1 < Exp.exp (k + 1) := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · definability
  case zero => intro _; simp
  case succ k ih =>
    intro hk; have hlt := lt_of_lt_of_le (lt_add_one k) hk
    obtain ⟨hlo, hhi⟩ := ih (le_of_lt hlt)
    rw [exp_succ, two_mul] at hhi
    rw [wordRankPrefix_succ, exp_succ, exp_succ (k + 1), two_mul, two_mul, exp_succ, two_mul]
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hy.2 k hlt)) with h0 | h1
    · rw [h0]; simp only [zero_add, mul_one, add_assoc]
      exact ⟨add_le_add_right hlo _, lt_of_lt_of_le (add_lt_add_right hhi _) (add_le_add_right (add_le_add_right le_self_add _) _)⟩
    · rw [h1, one_add_one_eq_two, mul_two, add_assoc]
      exact ⟨le_self_add, add_lt_add_right hhi _⟩

theorem wordRankHFS_bounds (x : V) :
    Exp.exp (WordNormalization.length x) ≤ wordRankHFS x + 1 ∧
      wordRankHFS x + 1 < Exp.exp (WordNormalization.length x + 1) :=
  wordRankPrefix_bounds (word_norm x) (lh (norm x)) (le_refl _)

theorem wordRankHFS_lt_of_length_lt {q y : V}
    (h : WordNormalization.length q < WordNormalization.length y) :
    wordRankHFS q < wordRankHFS y := by
  have hlt : wordRankHFS q + 1 < wordRankHFS y + 1 :=
    lt_of_lt_of_le (wordRankHFS_bounds q).2 <|
      le_trans (exp_monotone_le.mpr (lt_iff_succ_le.mp h)) (wordRankHFS_bounds y).1
  by_contra hge; exact not_lt_of_ge (add_le_add_left (not_lt.mp hge) 1) hlt

private theorem wordUnrankIter_inv (r t : V) :
    Word (π₁ (wordUnrankIter r t)) ∧
      Exp.exp (lh (π₁ (wordUnrankIter r t))) * π₂ (wordUnrankIter r t) +
        wordRankHFS (π₁ (wordUnrankIter r t)) = r ∧
      π₂ (wordUnrankIter r t) ≤ r - t := by
  induction t using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simp [wordUnrankIter, wordUnrankConstruction, wordRankHFS, word_zero, show lh (0 : V) = 0 by simpa [emptyset_def] using (lh_empty (V := V))]
  case succ t ih =>
    obtain ⟨hw, heq, hle⟩ := ih
    rw [show wordUnrankIter r (t + 1) = wordUnrankStep (wordUnrankIter r t) by
      simp [wordUnrankIter, wordUnrankConstruction], wordUnrankStep]
    set z := wordUnrankIter r t
    by_cases hc : π₂ z = 0
    · simp only [hc, ↓reduceIte]; exact ⟨hw, hc ▸ heq, Arithmetic.zero_le _⟩
    · have hb : (π₂ z - 1) % 2 < 2 := mod_lt _ Arithmetic.two_pos
      have hc_eq : 2 * ((π₂ z - 1) / 2) + ((π₂ z - 1) % 2 + 1) = π₂ z := by
        rw [← add_assoc, div_add_mod, sub_add_self_of_le (one_le_of_zero_lt _ (pos_iff_ne_zero.mpr hc))]
      simp only [hc, ↓reduceIte, pi₁_pair, pi₂_pair]
      refine ⟨hw.append hb, ?_, by rw [← Arithmetic.sub_sub]; exact le_trans (div_le _ _) (tsub_le_tsub_right hle 1)⟩
      rw [hw.1.lh_seqCons, wordRankHFS_seqCons hw hb, exp_succ,
        mul_comm 2 (Exp.exp (lh (π₁ z))), mul_assoc, ← add_assoc, ← mul_add, hc_eq, heq]

theorem wordUnrankHFS_word (r : V) : Word (wordUnrankHFS r) := (wordUnrankIter_inv r r).1

@[simp] theorem wordRankHFS_wordUnrankHFS (r : V) : wordRankHFS (wordUnrankHFS r) = r := by
  obtain ⟨_, heq, hle⟩ := wordUnrankIter_inv r r
  have hc0 : π₂ (wordUnrankIter r r) = 0 := le_antisymm (by simpa using hle) (Arithmetic.zero_le _)
  rw [wordUnrankHFS]; simpa [hc0] using heq

private theorem bit_mismatch_lt {p a b : V} (ha : a < p + p) (hb : p ≤ b) :
    p * (0 + 1) + a < p * (1 + 1) + b := by
  rw [zero_add, mul_one, one_add_one_eq_two, mul_two]
  exact lt_of_lt_of_le (add_assoc p p p ▸ add_lt_add_right ha p) (add_le_add_right hb (p + p))

theorem wordRankHFS_injective_on_words {u v : V} (hu : Word u) (hv : Word v)
    (h : wordRankHFS u = wordRankHFS v) : u = v := by
  have hlen : lh u = lh v := by
    rcases lt_trichotomy (lh u) (lh v) with hlt | heq | hgt
    · exact False.elim <| (ne_of_lt <| wordRankHFS_lt_of_length_lt (by simpa [hu, hv] using hlt)) h
    · exact heq
    · exact False.elim <| (ne_of_gt <| wordRankHFS_lt_of_length_lt (by simpa [hu, hv] using hgt)) h
  have hpre0 : wordRankPrefix u (lh u) = wordRankPrefix v (lh u) := by
    simpa [wordRankHFS, hu, hv, ← hlen] using h
  suffices ∀ d, wordRankPrefix u (lh u - d) = wordRankPrefix v (lh u - d) ∧
      ∀ i < lh u, lh u - d ≤ i → znth u i = znth v i by
    apply hu.1.lh_ext hv.1 hlen; intro i a b ha hb
    have hz := (this (lh u)).2 i (hu.1.lt_lh_of_mem ha) (by simp)
    rwa [hu.1.znth_eq_of_mem ha, hv.1.znth_eq_of_mem hb] at hz
  intro d; induction d using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    exact ⟨by simpa using hpre0, fun _ hi hge => False.elim ((not_lt_of_ge (by simpa using hge)) hi)⟩
  case succ d ih =>
    by_cases hd : lh u ≤ d
    · have hd' : lh u ≤ d + 1 := le_trans hd (by simp)
      simpa [sub_spec_of_le hd, sub_spec_of_le hd'] using ih
    · set k := lh u - (d + 1)
      have hk_succ : k + 1 = lh u - d := by simpa [k] using sub_succ_add_succ (not_le.mp hd) 0
      have hlt : k < lh u := lt_of_lt_of_le (lt_add_one k) (hk_succ ▸ sub_le_self _ _)
      have heq : wordRankPrefix u (k + 1) = wordRankPrefix v (k + 1) := hk_succ.symm ▸ ih.1
      obtain ⟨hlou, hhiu⟩ := wordRankPrefix_bounds hu k (le_of_lt hlt)
      obtain ⟨hlov, hhiv⟩ := wordRankPrefix_bounds hv k (hlen ▸ le_of_lt hlt)
      rw [exp_succ, two_mul] at hhiu hhiv
      have heq1 : Exp.exp k * (znth u k + 1) + (wordRankPrefix u k + 1) =
          Exp.exp k * (znth v k + 1) + (wordRankPrefix v k + 1) := by
        have := congrArg (· + 1) heq
        simpa only [wordRankPrefix_succ, add_assoc] using this
      have hzk : znth u k = znth v k := by
        rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hu.2 k hlt)) with hu0 | hu1 <;>
          rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hv.2 k (hlen ▸ hlt))) with hv0 | hv1
        · exact hu0.trans hv0.symm
        · exact False.elim ((ne_of_lt (bit_mismatch_lt hhiu hlov)) (by rwa [hu0, hv1] at heq1))
        · exact False.elim ((ne_of_gt (bit_mismatch_lt hhiv hlou)) (by rwa [hu1, hv0] at heq1))
        · exact hu1.trans hv1.symm
      rw [wordRankPrefix_succ, wordRankPrefix_succ, hzk] at heq
      refine ⟨add_left_cancel heq, fun i hi hki => ?_⟩
      rcases lt_or_eq_of_le hki with hik | rfl
      · exact ih.2 i hi (hk_succ ▸ lt_iff_succ_le.mp hik)
      · exact hzk

@[simp] theorem wordUnrankHFS_wordRankHFS (x : V) : wordUnrankHFS (wordRankHFS x) = norm x := by
  apply wordRankHFS_injective_on_words (wordUnrankHFS_word _) (word_norm x)
  rw [wordRankHFS_wordUnrankHFS]; simp [wordRankHFS, WordNormalization.length]

@[simp] theorem wordRankHFS_encodeWordNat (w : List Bool) :
    (wordRankHFS (encodeWordNat w : Nat) : Nat) = wordRank w := by
  induction w using List.reverseRecOn with
  | nil =>
      simp [encodeWordNat, encodeSeqNat, wordRank, wordRankHFS, WordNormalization.length, lh_zero_nat]
  | append_singleton xs b ih =>
      have henc : encodeWordNat (xs ++ [b]) = (encodeWordNat xs ⁀' (if b then 1 else 0) : Nat) := by
        rw [encodeWordNat_eq, encodeWordNat_eq, encodeWord, encodeWord, encodeFrom_append]; rfl
      have hw : Word (encodeWordNat xs : Nat) := by rw [encodeWordNat_eq]; exact encodeWord_word xs
      have hb : ((if b then 1 else 0) : Nat) < 2 := by cases b <;> decide
      have hlh : (lh (encodeWordNat xs : Nat) : Nat) = xs.length := by
        simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) xs
      rw [henc, wordRankHFS_seqCons hw hb, ih, hlh, exp_nat_eq_two_pow, wordRank_snoc]
      cases b <;> rfl

theorem wordRankHFS_encodeWord_cast (w : List Bool) :
    wordRankHFS (encodeWord (V := V) w) = (wordRank w : V) := by
  rw [← encodeWordNat_cast]
  simpa [wordRankHFS_encodeWordNat] using
    (DefinedFunction.shigmaOne_absolute_func V wordRankHFS_defined wordRankHFS_defined ![encodeWordNat w]).symm

@[simp] theorem wordUnrankHFS_nat (r : Nat) :
    (wordUnrankHFS (r : Nat) : Nat) = encodeWordNat (wordUnrank r) := by
  have h1 : wordRankHFS (V := Nat) (encodeWordNat (wordUnrank r)) = r := by
    rw [wordRankHFS_encodeWordNat, wordRank_wordUnrank]
  simpa [encodeWordNat_eq] using (congrArg (wordUnrankHFS (V := Nat)) h1).symm

theorem wordUnrankHFS_natCast (r : Nat) :
    wordUnrankHFS (r : V) = encodeWord (V := V) (wordUnrank r) := by
  simpa [wordUnrankHFS_nat] using
    (DefinedFunction.shigmaOne_absolute_func V wordUnrankHFS_defined wordUnrankHFS_defined ![r]).symm

end ArithmeticDyadicRank

end PNP.HFSWordTable
