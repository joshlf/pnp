import PNP.WordNormalization
import PNP.FreshBlock
import PNP.ClockedDiagonal

/-!
# HFS Word/Table Encoders and Dyadic Word Ranking (`PNP.HFSWordTable`)

This module bridges external `List Bool` / `List (List Bool)` encodings and
`Foundation`'s hereditarily finite set (HFS) arithmetic sequences in `𝗜𝚺₁`:

1. **Primitive-recursive `𝚺ᴬ₀` decision wrappers (`decideDelta0₁`–`decideDelta0₃`,
   `primrec_decide_delta0₁`–`primrec_decide_delta0₃`)**: Packages `Foundation`'s
   `delta0_primrec` for 1-, 2-, and 3-argument `𝚺ᴬ₀` semisentences (using
   `Classical.dec` for the `Bool` wrapper while proving `Primrec`).
2. **HFS sequence, word, and table encoders (`hfsInsertNat`, `hfsSeqConsNat`,
   `encodeSeqNat`, `encodeWordNat`, `encodeTableNat`)**: Choice-free
   primitive-recursive encoders agreeing with `Foundation` Ackermann HFS
   sequences and `ArithmeticCoding.encodeWord`.
3. **Malformed-safe `𝚺ᴬ₀` table membership (`TableMem`, `tableMemDef`,
   `isSeqNat`, `tableMemNat`)**: Defines HFS sequence-table membership inside
   `𝗜𝚺₁` via a bounded `𝚺ᴬ₀` formula (normalizing the queried word via `norm`),
   proves exact agreement with `w ∈ S` on encoded tables, and provides a
   primitive-recursive external checker `tableMemNat`.
4. **Length-monotone dyadic word bijection (`wordRank`, `wordUnrank`,
   `wordRankEquiv`, `wordRankHFS`, `wordUnrankHFS`)**: Implements the standard
   bijective base-2 (`1`/`2`-digit) bijection `List Bool ≃ Nat` (`[] ↦ 0`,
   `[false] ↦ 1`, `[true] ↦ 2`, ...), proves `2^|xs| ≤ wordRank xs + 1 < 2^(|xs|+1)`
   and length monotonicity, and internalizes both directions as `𝚺ᴬ₁`-definable
   `PR.Blueprint 1` functions in every `𝗜𝚺₁` model `V`, proving mutual inversion
   and absoluteness against `Nat`.
-/
namespace PNP.HFSWordTable
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization
open LogicalConnective.Prop Bounding.HierarchySymbol

local instance (priority := high) {V : Type*} [ORingStructure V] : Nonempty V := ⟨0⟩
private abbrev abs0 := @Arithmetic.DefinedFunction.sigmaZero_absolute_func
private abbrev abs1 := @Arithmetic.DefinedFunction.shigmaOne_absolute_func

private theorem pLe {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Γ : SigmaPiDelta} {k : Nat} {a b : (Fin k → V) → V}
    (ha : 𝚺ᴬ₁.DefinableFunction a) (hb : 𝚺ᴬ₁.DefinableFunction b) :
    (mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable (fun v => a v ≤ b v) :=
  (show (fun v => ¬b v < a v) = _ from funext fun _ => propext not_lt) ▸ Definable.not (DefinableRel.comp DefinableRel.lt hb ha)

section ClassicalDecide
open scoped Classical
/-- `Bool` decision wrapper for a unary `𝚺ᴬ₀` semisentence on `Nat` (noncomputable via `Classical`). -/
noncomputable def decideDelta0₁ (φ : 𝚺ᴬ₀.Semisentence 1) (x : Nat) : Bool := decide (φ.val.Evalb ![x])
/-- `Bool` decision wrapper for a binary `𝚺ᴬ₀` semisentence on `Nat × Nat`. -/
noncomputable def decideDelta0₂ (φ : 𝚺ᴬ₀.Semisentence 2) (p : Nat × Nat) : Bool := decide (φ.val.Evalb ![p.1, p.2])
/-- `Bool` decision wrapper for a ternary `𝚺ᴬ₀` semisentence on `Nat × (Nat × Nat)`. -/
noncomputable def decideDelta0₃ (φ : 𝚺ᴬ₀.Semisentence 3) (p : Nat × (Nat × Nat)) : Bool := decide (φ.val.Evalb ![p.1, p.2.1, p.2.2])
end ClassicalDecide

/-- `decideDelta0₁ φ x = true` iff `φ` holds of `x` in `Nat`. -/
@[simp] theorem decideDelta0₁_eq_true (φ : 𝚺ᴬ₀.Semisentence 1) (x : Nat) :
    decideDelta0₁ φ x = true ↔ φ.val.Evalb ![x] := by simp [decideDelta0₁]
/-- `decideDelta0₂ φ p = true` iff `φ` holds of `(p.1, p.2)` in `Nat`. -/
@[simp] theorem decideDelta0₂_eq_true (φ : 𝚺ᴬ₀.Semisentence 2) (p : Nat × Nat) :
    decideDelta0₂ φ p = true ↔ φ.val.Evalb ![p.1, p.2] := by simp [decideDelta0₂]
/-- `decideDelta0₃ φ p = true` iff `φ` holds of `(p.1, p.2.1, p.2.2)` in `Nat`. -/
@[simp] theorem decideDelta0₃_eq_true (φ : 𝚺ᴬ₀.Semisentence 3) (p : Nat × (Nat × Nat)) :
    decideDelta0₃ φ p = true ↔ φ.val.Evalb ![p.1, p.2.1, p.2.2] := by simp [decideDelta0₃]

section PrimrecNat
open Primrec

private theorem primrec_decide_delta0_aux {α : Type*} [Primcodable α] {k : Nat} (φ : 𝚺ᴬ₀.Semisentence k)
    {v : α → List.Vector Nat k} (hv : Primrec v) {f : α → Bool} (hf : ∀ a, f a = true ↔ φ.val.Evalb (v a).get) : Primrec f := by
  classical
  exact ((delta0_primrec Empty.elim φ.sigma_prop).comp hv).decide.of_eq fun a =>
    Bool.eq_iff_iff.mpr <| by simpa [Semiformula.Evalb] using (hf a).symm

/-- Every unary `𝚺ᴬ₀` predicate on `Nat` is primitive recursive. -/
theorem primrec_decide_delta0₁ (φ : 𝚺ᴬ₀.Semisentence 1) : Primrec (decideDelta0₁ φ) :=
  primrec_decide_delta0_aux φ (vector_cons.comp Primrec.id (const .nil)) fun _ => by simp [decideDelta0₁, List.Vector.cons_get]

/-- Every binary `𝚺ᴬ₀` predicate on `Nat × Nat` is primitive recursive. -/
theorem primrec_decide_delta0₂ (φ : 𝚺ᴬ₀.Semisentence 2) : Primrec (decideDelta0₂ φ) :=
  primrec_decide_delta0_aux φ (vector_cons.comp fst (vector_cons.comp snd (const .nil))) fun _ => by simp [decideDelta0₂, List.Vector.cons_get]

/-- Every ternary `𝚺ᴬ₀` predicate on `Nat × (Nat × Nat)` is primitive recursive. -/
theorem primrec_decide_delta0₃ (φ : 𝚺ᴬ₀.Semisentence 3) : Primrec (decideDelta0₃ φ) :=
  primrec_decide_delta0_aux φ (vector_cons.comp fst (vector_cons.comp (fst.comp snd)
    (vector_cons.comp (snd.comp snd) (const .nil)))) fun _ => by simp [decideDelta0₃, List.Vector.cons_get]

/-- Choice-free Ackermann bit-insertion on `Nat`: sets bit `r` of `s` if not already set. -/
def hfsInsertNat (r s : Nat) : Nat := if s.testBit r then s else s + 2 ^ r

/-- `hfsInsertNat` is primitive recursive in `(r, s)`. -/
theorem hfsInsertNat_primrec : Primrec₂ hfsInsertNat :=
  (cond (FreshBlock.testBit_primrec.comp snd fst) snd (nat_add.comp snd (ClockedDiagonal.pow_primrec.comp (const 2) fst))).of_eq
    fun _ => by simp [hfsInsertNat, Bool.cond_eq_ite]

/-- `hfsInsertNat r s` equals `Foundation`'s HFS element insertion `insert r s` on `Nat`. -/
theorem hfsInsertNat_eq_insert (r s : Nat) : hfsInsertNat r s = (insert r s : Nat) := by
  rw [hfsInsertNat, nat_insert_eq, Nat.testBit_eq_decide_div_mod_eq]; by_cases h : s / 2 ^ r % 2 = 1 <;> simp [h]

/-- Appends value `x` at index `l` to HFS sequence code `s` by inserting `Nat.pair l x`. -/
def hfsSeqConsNat (s l x : Nat) : Nat := hfsInsertNat (Nat.pair l x) s

/-- `hfsSeqConsNat` is primitive recursive. -/
theorem hfsSeqConsNat_primrec : Primrec (fun v : Nat × (Nat × Nat) => hfsSeqConsNat v.1 v.2.1 v.2.2) :=
  hfsInsertNat_primrec.comp (Primrec.encode.comp snd) fst

/-- When `l = lh s`, `hfsSeqConsNat s l x` equals `Foundation`'s sequence append `s ⁀' x`. -/
theorem hfsSeqConsNat_eq_seqCons {s l x : Nat} (hl : l = (lh s : Nat)) :
    hfsSeqConsNat s l x = (s ⁀' x : Nat) := by
  subst hl; rw [hfsSeqConsNat, hfsInsertNat_eq_insert, seqCons, nat_pair_eq]

/-- Choice-free HFS sequence encoder on `List Nat` built by left-folding `hfsSeqConsNat`. -/
def encodeSeqNat (xs : List Nat) : Nat :=
  (xs.foldl (fun sl x => (hfsSeqConsNat sl.1 sl.2 x, sl.2 + 1)) (0, 0)).1

/-- `encodeSeqNat` is primitive recursive. -/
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
      have hl' := hs.lh_seqCons x
      simp only [List.foldl_cons, hfsSeqConsNat_eq_seqCons rfl, ← hl', List.length_cons]
      rw [ih _ (hs.seqCons x), hl', Nat.add_assoc, Nat.add_comm 1]

private theorem encodeSeqNat_spec (xs : List Nat) :
    Seq (encodeSeqNat xs : Nat) ∧ (lh (encodeSeqNat xs : Nat) : Nat) = xs.length ∧
      ∀ (j : Nat) (hj : j < xs.length), (znth (encodeSeqNat xs : Nat) j : Nat) = xs[j] := by
  rw [encodeSeqNat_eq_foldl]; induction xs using List.reverseRecOn with
  | nil => exact ⟨sequence_zero, lh_zero_nat, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | append_singleton xs x ih =>
      obtain ⟨hseq, hlh, hznth⟩ := ih
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      refine ⟨hseq.seqCons x, by rw [hseq.lh_seqCons, hlh], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · simp only [List.getElem_append_left hj']; rw [znth_append_old hseq (hlh ▸ hj'), hznth j hj']
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hlh ▸ znth_append_last hseq x

/-- Choice-free HFS word encoder mapping `List Bool` to an HFS sequence of `0`/`1` bits. -/
def encodeWordNat (xs : List Bool) : Nat := encodeSeqNat (xs.map fun b => if b then 1 else 0)

/-- `encodeWordNat` is primitive recursive. -/
theorem encodeWordNat_primrec : Primrec encodeWordNat := open Primrec in
  encodeSeqNat_primrec.comp <| list_map Primrec.id <| (ite (Primrec.eq.comp snd (const true)) (const 1) (const 0)).to₂

/-- `encodeWordNat xs` agrees identically with `ArithmeticCoding.encodeWord (V := Nat) xs`. -/
theorem encodeWordNat_eq (xs : List Bool) : encodeWordNat xs = encodeWord (V := Nat) xs := by
  simp [encodeWordNat, encodeSeqNat_eq_foldl, encodeWord, encodeFrom, List.foldl_map]

/-- For `i < xs.length`, the `i`-th entry of `encodeWordNat xs` is `1` if `xs[i]` and `0` otherwise. -/
theorem znth_encodeWordNat (xs : List Bool) {i : Nat} (hi : i < xs.length) :
    (znth (encodeWordNat xs : Nat) i : Nat) = if xs[i] then 1 else 0 := by
  have h := (encodeSeqNat_spec (xs.map fun b => if b then 1 else 0)).2.2 i (by simpa)
  simpa [encodeWordNat] using h

/-- `encodeWordNat` is injective on `List Bool`. -/
theorem encodeWordNat_injective : Function.Injective encodeWordNat := by
  intro xs ys h
  have hl : xs.length = ys.length := by simpa [encodeWordNat_eq, encodeWord_length] using congrArg (lh (V := Nat)) h
  refine List.ext_getElem hl fun i hix hiy => ?_
  have hz := congrArg (znth · i) h
  rw [znth_encodeWordNat xs hix, znth_encodeWordNat ys hiy] at hz
  cases h1 : xs[i] <;> cases h2 : ys[i] <;> simp_all

/-- Choice-free HFS table encoder mapping a finite word list `S : List (List Bool)` to a sequence of encoded words. -/
def encodeTableNat (S : List (List Bool)) : Nat := encodeSeqNat (S.map encodeWordNat)

/-- `encodeTableNat` is primitive recursive. -/
theorem encodeTableNat_primrec : Primrec encodeTableNat := open Primrec in
  encodeSeqNat_primrec.comp (list_map Primrec.id (encodeWordNat_primrec.comp snd).to₂)

/-- Every encoded table `encodeTableNat S` is a valid HFS sequence (`Seq`). -/
theorem encodeTableNat_seq (S : List (List Bool)) : Seq (encodeTableNat S : Nat) :=
  (encodeSeqNat_spec (S.map encodeWordNat)).1

/-- The HFS sequence length `lh (encodeTableNat S)` equals `S.length`. -/
@[simp] theorem lh_encodeTableNat (S : List (List Bool)) : (lh (encodeTableNat S : Nat) : Nat) = S.length := by
  simpa [encodeTableNat] using (encodeSeqNat_spec (S.map encodeWordNat)).2.1

/-- For `i < S.length`, the `i`-th entry of `encodeTableNat S` is `encodeWordNat S[i]`. -/
@[simp] theorem znth_encodeTableNat (S : List (List Bool)) {i : Nat} (hi : i < S.length) :
    (znth (encodeTableNat S : Nat) i : Nat) = encodeWordNat S[i] := by
  have h := (encodeSeqNat_spec (S.map encodeWordNat)).2.2 i (by simpa)
  simpa [encodeTableNat] using h

/-- The empty table encodes to `0`. -/
@[simp] theorem encodeTableNat_nil : encodeTableNat [] = 0 := rfl

/-- Appending a word `w` to table `S` corresponds to HFS sequence append `encodeTableNat S ⁀' encodeWordNat w`. -/
theorem encodeTableNat_snoc (S : List (List Bool)) (w : List Bool) :
    encodeTableNat (S ++ [w]) = (encodeTableNat S ⁀' encodeWordNat w : Nat) := by
  simp [encodeTableNat, encodeSeqNat_eq_foldl, List.foldl_append]

section TableMembership
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Internal `V`-level table membership: `e` is a valid HFS sequence containing `norm x` at some index `i < lh e`. -/
def TableMem (e x : V) : Prop := Seq e ∧ ∃ i < lh e, znth e i = norm x

/-- Bounded `𝚺ᴬ₀` formula defining `TableMem e x`, bounding `lh e ≤ 2 * e` and `norm x ≤ x`. -/
def tableMemDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “e x. :Seq e ∧ ∃ l <⁺ 2 * e, !lhDef l e ∧ ∃ i < l, ∃ y <⁺ x, !normDef y x ∧ !znthDef y e i”

/-- Semantic characterization of `tableMemDef` as `TableMem` in any `𝗜𝚺₁` model `V`. -/
@[simp] theorem tableMemDef_eval (e x : V) : tableMemDef.val.Evalb ![e, x] ↔ TableMem e x := by
  simp [tableMemDef, TableMem]; intro _
  exact ⟨fun ⟨i, hi, _, hz⟩ => ⟨i, hi, hz⟩, fun ⟨i, hi, hz⟩ => ⟨i, hi, hz ▸ norm_le x, hz⟩⟩

instance tableMem_defined : 𝚺ᴬ₀-Relation[V] TableMem via tableMemDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact tableMemDef_eval _ _
instance tableMem_definable : 𝚺ᴬ₀-Relation[V] TableMem := tableMem_defined.to_definable

/-- Casting `encodeWordNat xs : Nat` into any `𝗜𝚺₁` model `V` equals `encodeWord (V := V) xs`. -/
@[simp] theorem encodeWordNat_cast (xs : List Bool) : ((encodeWordNat xs : Nat) : V) = encodeWord (V := V) xs := by
  rw [encodeWordNat_eq]
  suffices ∀ (s : Nat) ys, ((encodeFrom s ys : Nat) : V) = encodeFrom (s : V) ys by simpa [encodeWord] using this 0 xs
  intro s ys; induction ys generalizing s with
  | nil => rfl
  | cons b ys ih =>
      change ((encodeFrom (s ⁀' if b then 1 else 0) ys : Nat) : V) = encodeFrom ((s : V) ⁀' if b then 1 else 0) ys
      rw [ih, seqCons_absolute]; cases b <;> simp

/-- In any `𝗜𝚺₁` model `V`, `TableMem (encodeTableNat S : V) x` holds iff `norm x` equals `encodeWord w` for some `w ∈ S`. -/
theorem tableMem_encodeTableNat (S : List (List Bool)) (x : V) :
    TableMem (V := V) (encodeTableNat S : V) x ↔ ∃ w ∈ S, norm x = encodeWord (V := V) w := by
  have hseq : Seq ((encodeTableNat S : Nat) : V) := (Defined.sigmaZero_absolute V seq_defined seq_defined ![encodeTableNat S]).mp (encodeTableNat_seq S)
  have hlh : lh ((encodeTableNat S : Nat) : V) = (S.length : V) := by
    simpa [lh_encodeTableNat] using (abs0 V lh_defined lh_defined ![encodeTableNat S]).symm
  have hz (j : Nat) (hj : j < S.length) : znth ((encodeTableNat S : Nat) : V) j = encodeWord (V := V) S[j] := by
    simpa [znth_encodeTableNat S hj] using (abs0 V znth_defined znth_defined ![encodeTableNat S, j]).symm
  simp only [TableMem, hseq, hlh, true_and]; constructor
  · rintro ⟨i, hi, hzi⟩; rw [← numeral_eq_natCast] at hi
    obtain ⟨j, rfl⟩ := lt_numeral_iff.mp hi; rw [numeral_eq_natCast, hz j j.isLt] at hzi
    exact ⟨S[j], List.getElem_mem j.isLt, hzi.symm⟩
  · rintro ⟨w, hw, hnorm⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    exact ⟨(j : V), by exact_mod_cast hj, (hz j hj).trans hnorm.symm⟩

/-- If every word in `S` starts with `true`, then any valid `Word y` belonging to `encodeTableNat S` in `V`
has positive length and leading bit `znth y 0 = 1`. -/
theorem tableMem_reserved_prefix {S : List (List Bool)} (hS : ∀ w ∈ S, ∃ z, w = true :: z) {y : V}
    (hy : Word y) (hmem : TableMem (V := V) (encodeTableNat S : V) y) : 0 < lh y ∧ znth y 0 = 1 := by
  obtain ⟨w, hw, heq⟩ := (tableMem_encodeTableNat S y).mp hmem; obtain ⟨z, rfl⟩ := hS w hw
  have hy' : y = ((encodeWordNat (true :: z) : Nat) : V) := by simpa [norm_of_word hy] using heq
  have hl : lh y = ((z.length + 1 : Nat) : V) := by simpa [hy'] using encodeWord_length (V := V) (true :: z)
  refine ⟨by rw [hl]; exact_mod_cast Nat.zero_lt_succ z.length, ?_⟩
  simpa [hy', znth_encodeWordNat (true :: z) (Nat.zero_lt_succ _)] using (abs0 V znth_defined znth_defined ![encodeWordNat (true :: z), 0]).symm

end TableMembership

private theorem nat_testBit_iff_mem (u e : Nat) : e.testBit u = true ↔ (u : Nat) ∈ (e : Nat) := by
  rw [nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- Decidable `Bool` recognizer testing whether `e : Nat` is a well-formed HFS sequence (`Seq e`). -/
def isSeqNat (e : Nat) : Bool :=
  (List.range (e + 1)).any fun l =>
    encodeSeqNat ((List.range l).map fun i => ((List.range e).find? fun y => e.testBit (Nat.pair i y)).getD 0) == e

/-- Decidable `Bool` checker testing whether HFS code `e` is a valid sequence containing `encodeWordNat w`. -/
def tableMemNat (e : Nat) (w : List Bool) : Bool :=
  isSeqNat e && (List.range e).any fun i => e.testBit (Nat.pair i (encodeWordNat w))

/-- `isSeqNat e = true` iff `Seq (e : Nat)`. -/
theorem isSeqNat_iff (e : Nat) : isSeqNat e = true ↔ Seq (e : Nat) := by
  simp only [isSeqNat, List.any_eq_true, List.mem_range, beq_iff_eq, Nat.lt_succ_iff]
  refine ⟨fun ⟨_, _, heq⟩ => heq ▸ (encodeSeqNat_spec _).1, fun hs => ⟨lh (e : Nat), ?_, ?_⟩⟩
  · cases hl : (lh (e : Nat) : Nat) with
    | zero => exact Nat.zero_le _
    | succ k => obtain ⟨_, hy⟩ := hs.exists (hl.symm ▸ Nat.lt_add_one k); exact Nat.succ_le_of_lt (lt_of_mem_dom hy)
  · let fy i := (List.range e).find? fun y => e.testBit (Nat.pair i y)
    let xs := (List.range (lh (e : Nat))).map fun i => (fy i).getD 0
    obtain ⟨hseq, hlh, hznth⟩ := encodeSeqNat_spec xs
    apply hseq.lh_ext hs (by simpa [xs] using hlh); intro i a b ha hb
    have hi := hs.lt_lh_of_mem hb
    have hf : fy i = some (znth e i) := by
      rcases hfind : fy i with _ | y
      · have hm := hs.znth hi
        exact False.elim <| List.find?_eq_none.mp hfind (znth e i) (List.mem_range.mpr (lt_of_mem_rng hm))
          ((nat_testBit_iff_mem _ _).mpr (by simpa [nat_pair_eq] using hm))
      · have hy := (nat_testBit_iff_mem _ _).mp (List.find?_some (p := fun y => e.testBit (Nat.pair i y)) hfind)
        exact congrArg some (hs.znth_eq_of_mem (by simpa [nat_pair_eq] using hy)).symm
    have ha' := (hseq.znth_eq_of_mem ha).symm.trans (hznth i (by simpa [xs] using hi))
    simpa [xs, hf, hs.znth_eq_of_mem hb] using ha'

/-- `tableMemNat e w = true` iff `TableMem (V := Nat) e (encodeWordNat w)`. -/
theorem tableMemNat_iff (e : Nat) (w : List Bool) :
    tableMemNat e w = true ↔ TableMem (V := Nat) e (encodeWordNat w) := by
  simp only [tableMemNat, Bool.and_eq_true, isSeqNat_iff, List.any_eq_true, List.mem_range, nat_testBit_iff_mem, TableMem,
    encodeWordNat_eq w ▸ norm_encodeWord w]
  refine and_congr_right fun hs => ⟨fun ⟨i, _, hi⟩ => ?_, fun ⟨i, hi, hzi⟩ => ?_⟩
  · rw [← nat_pair_eq] at hi; exact ⟨i, hs.lt_lh_of_mem hi, hs.znth_eq_of_mem hi⟩
  · have hm := hzi ▸ hs.znth hi; exact ⟨i, lt_of_mem_dom hm, by rwa [← nat_pair_eq]⟩

/-- `tableMemNat` is primitive recursive in `(e, w)`. -/
theorem tableMemNat_primrec : Primrec₂ tableMemNat :=
  ((primrec_decide_delta0₂ tableMemDef).comp (Primrec.fst.pair (encodeWordNat_primrec.comp Primrec.snd))).of_eq
    fun ⟨e, w⟩ => Bool.eq_iff_iff.mpr <| (decideDelta0₂_eq_true tableMemDef (e, encodeWordNat w)).trans <|
      (tableMemDef_eval (V := Nat) e (encodeWordNat w)).trans (tableMemNat_iff e w).symm

/-- On any encoded table `encodeTableNat S`, `tableMemNat` decides list membership `w ∈ S`. -/
@[simp] theorem tableMemNat_encodeTableNat (S : List (List Bool)) (w : List Bool) :
    tableMemNat (encodeTableNat S) w = decide (w ∈ S) := by
  apply Bool.eq_iff_iff.mpr
  have htab := tableMem_encodeTableNat (V := Nat) S (encodeWordNat w)
  simp only [natCast_nat] at htab
  rw [tableMemNat_iff, htab, encodeWordNat_eq, norm_encodeWord, decide_eq_true_eq]
  exact ⟨fun ⟨u, hu, heq⟩ => encodeWordNat_injective (by simpa [encodeWordNat_eq] using heq) ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩

/-- Length-monotone dyadic rank `List Bool → Nat`: `[] ↦ 0`, `b :: xs ↦ 2 * wordRank xs + (if b then 2 else 1)`. -/
def wordRank : List Bool → Nat
  | [] => 0
  | b :: xs => 2 * wordRank xs + if b then 2 else 1

private def unrankStep (p : Nat × List Bool) : Nat × List Bool :=
  if p.1 = 0 then p else ((p.1 - 1) / 2, (((p.1 - 1) % 2) == 1) :: p.2)

/-- Inverse of `wordRank`: iteratively extracts bijective base-2 digits for `r` steps and reverses. -/
def wordUnrank (r : Nat) : List Bool := (unrankStep^[r] (r, [])).2.reverse

section PrimrecRank
open Primrec
/-- `wordRank` is primitive recursive. -/
theorem wordRank_primrec : Primrec wordRank := by
  refine (list_foldr Primrec.id (const 0) <| to₂ <| nat_add.comp (nat_mul.comp (const 2) (snd.comp snd))
    (ite (Primrec.eq.comp (fst.comp snd) (const true)) (const 2) (const 1))).of_eq fun xs => ?_
  induction xs with | nil => rfl | cons b xs ih => simpa [wordRank, ih]

/-- `wordUnrank` is primitive recursive. -/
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
  | nil => cases b <;> rfl
  | cons a xs ih =>
      simp only [List.cons_append, List.length_cons, wordRank, Nat.pow_succ]
      rw [ih, Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 2]

/-- `wordRank` is injective on `List Bool`. -/
theorem wordRank_injective : Function.Injective wordRank := by
  intro xs ys h; induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons b _ => cases b <;> simp [wordRank] at h
  | cons a xs ih =>
      cases ys with
      | nil => cases a <;> simp [wordRank] at h
      | cons b ys =>
          cases a <;> cases b <;> simp only [wordRank, ↓reduceIte, Bool.false_eq_true] at h <;>
            first | exact congrArg (_ :: ·) (ih (Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel h)))
                  | (have hm := congrArg (· % 2) h; simp [Nat.add_mod, Nat.mul_mod_right] at hm)

/-- Rank `0` unranks to the empty word `[]`. -/
@[simp] theorem wordUnrank_zero : wordUnrank 0 = [] := rfl

private theorem unrank_div_mod {m : Nat} (hm : m ≠ 0) :
    2 * ((m - 1) / 2) + (if ((m - 1) % 2 == 1) then 2 else 1) = m := by
  have hdm := (congrArg (· + 1) (Nat.div_add_mod (m - 1) 2)).trans (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm))
  rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h <;> rw [h] at hdm ⊢
  · exact Nat.add_zero _ ▸ hdm
  · exact (Nat.add_assoc _ 1 1).symm.trans hdm

/-- `wordRank` is a left inverse of `wordUnrank`. -/
@[simp] theorem wordRank_wordUnrank (r : Nat) : wordRank (wordUnrank r) = r := by
  suffices ∀ k, let p := unrankStep^[k] (r, [])
      p.1 ≤ r - k ∧ 2 ^ p.2.length * p.1 + wordRank p.2.reverse = r by
    obtain ⟨h0, heq⟩ := this r
    simpa [wordUnrank, Nat.eq_zero_of_le_zero (Nat.sub_self r ▸ h0)] using heq
  intro k; induction k with
  | zero => simp [wordRank]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      set p := unrankStep^[k] (r, []); obtain ⟨hle, heq⟩ := ih
      by_cases hp : p.1 = 0
      · simpa [unrankStep, hp] using heq
      · simp only [unrankStep, hp, ↓reduceIte, List.length_cons, List.reverse_cons, wordRank_snoc, List.length_reverse, Nat.pow_succ]
        refine ⟨(Nat.div_le_self _ 2).trans (Nat.sub_sub r k 1 ▸ Nat.sub_le_sub_right hle 1), ?_⟩
        rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, unrank_div_mod hp, heq]

/-- `wordUnrank` is a left inverse of `wordRank`. -/
@[simp] theorem wordUnrank_wordRank (xs : List Bool) : wordUnrank (wordRank xs) = xs :=
  wordRank_injective (wordRank_wordUnrank (wordRank xs))

/-- Explicit equivalence `List Bool ≃ Nat` given by `wordRank` and `wordUnrank`. -/
def wordRankEquiv : List Bool ≃ Nat := ⟨wordRank, wordUnrank, wordUnrank_wordRank, wordRank_wordUnrank⟩

/-- Exact dyadic length bracket: `2^|xs| ≤ wordRank xs + 1 < 2^(|xs| + 1)`. -/
theorem wordRank_bounds (xs : List Bool) :
    2 ^ xs.length ≤ wordRank xs + 1 ∧ wordRank xs + 1 < 2 ^ (xs.length + 1) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
      have hlo := Nat.mul_comm 2 _ ▸ Nat.mul_succ 2 _ ▸ Nat.mul_le_mul_left 2 ih.1
      have hhi : 2 * wordRank xs + 3 < 2 ^ (xs.length + 1) * 2 := by
        rw [Nat.mul_comm _ 2]; exact Nat.lt_of_succ_le (by simpa [Nat.mul_add, Nat.add_assoc] using Nat.mul_le_mul_left 2 ih.2)
      simp only [List.length_cons, wordRank, Nat.pow_succ]; cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact ⟨hlo, (Nat.lt_succ_self _).trans hhi⟩
      · exact ⟨Nat.le_succ_of_le hlo, hhi⟩

/-- Strict length monotonicity: shorter words have strictly smaller `wordRank`. -/
theorem wordRank_lt_of_length_lt {q y : List Bool} (h : q.length < y.length) : wordRank q < wordRank y :=
  Nat.lt_of_succ_lt_succ <| (wordRank_bounds q).2.trans_le <| (Nat.pow_le_pow_right Nat.zero_lt_two h).trans (wordRank_bounds y).1

/-- Contrapositive length bound: `wordRank x ≤ wordRank y` implies `x.length ≤ y.length`. -/
theorem length_le_of_wordRank_le {x y : List Bool} (h : wordRank x ≤ wordRank y) : x.length ≤ y.length := by
  by_contra hlt; exact Nat.not_lt.mpr h (wordRank_lt_of_length_lt (Nat.lt_of_not_ge hlt))

section ArithmeticDyadicRank
open DefinableFunction (var const)
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
private theorem bit_cases {x : V} (h : x < 2) : x = 0 ∨ x = 1 := le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp h)

/-- `PR.Blueprint 1` accumulating `∑_{i < k} 2^i * (znth y i + 1)` inside `𝗜𝚺₁`. -/
def wordRankBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z y. z = 0”
  succ := .mkSigma “u z i y. ∃ p b, !expDef p i ∧ !znthDef b y i ∧ u = p * (b + 1) + z”

/-- `PR.Construction` realizing `wordRankBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def wordRankConstruction : PR.Construction V wordRankBlueprint where
  zero := fun _ => 0
  succ := fun v i z => Exp.exp i * (znth (v 0) i + 1) + z
  zero_defined := .mk fun _ => by simp [wordRankBlueprint]
  succ_defined := .mk fun _ => by simp [wordRankBlueprint]

/-- Internal partial-prefix dyadic rank `wordRankPrefix y k = ∑_{i < k} 2^i * (znth y i + 1)` in `V`. -/
noncomputable def wordRankPrefix (y k : V) : V := wordRankConstruction.result ![y] k
/-- `𝚺ᴬ₁` graph formula for `fun k y => wordRankPrefix y k`. -/
def wordRankPrefixDef : 𝚺ᴬ₁.Semisentence 3 := wordRankBlueprint.resultDef
instance wordRankPrefix_defined : 𝚺ᴬ₁-Function₂[V] (fun k y => wordRankPrefix y k) via wordRankPrefixDef :=
  .mk fun _ => by simp [wordRankPrefixDef, wordRankConstruction.result_defined_iff]; rfl
/-- Argument-reordered `𝚺ᴬ₁` graph formula for `wordRankPrefix` (`(out, y, k)`). -/
def wordRankPrefixOrderedDef : 𝚺ᴬ₁.Semisentence 3 := wordRankPrefixDef.rew (Rew.subst ![#0, #2, #1])
instance wordRankPrefix_ordered_defined : 𝚺ᴬ₁-Function₂[V] wordRankPrefix via wordRankPrefixOrderedDef :=
  .mk fun _ => by simp [wordRankPrefixOrderedDef]
instance wordRankPrefix_definable : 𝚺ᴬ₁-Function₂[V] wordRankPrefix := wordRankPrefix_ordered_defined.to_definable

/-- Internal dyadic rank of any `x : V` (normalized via `norm x` and `WordNormalization.length x`). -/
noncomputable def wordRankHFS (x : V) : V := wordRankPrefix (norm x) (WordNormalization.length x)
/-- `𝚺ᴬ₁` graph formula for `wordRankHFS`. -/
def wordRankHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r x. ∃ y l, !normDef y x ∧ !WordNormalization.lengthDef l x ∧ !wordRankPrefixDef r l y”
/-- Semantic characterization of `wordRankHFSDef` as `r = wordRankHFS x` in `V`. -/
@[simp] theorem wordRankHFSDef_eval (r x : V) : wordRankHFSDef.val.Evalb ![r, x] ↔ r = wordRankHFS x := by
  simp [wordRankHFSDef, wordRankHFS]
instance wordRankHFS_defined : 𝚺ᴬ₁-Function₁[V] wordRankHFS via wordRankHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact wordRankHFSDef_eval _ _
instance wordRankHFS_definable : 𝚺ᴬ₁-Function₁[V] wordRankHFS := wordRankHFS_defined.to_definable

/-- `PR.Blueprint 1` iterating the bijective base-2 digit-extraction step `wordUnrankStep` in `𝗜𝚺₁`. -/
def wordUnrankBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z r. !pairDef z 0 r”
  succ := .mkSigma “u z i r. ∃ s c, !pi₁Def s z ∧ !pi₂Def c z ∧
    ((c = 0 ∧ u = z) ∨ (c ≠ 0 ∧ ∃ c1 b c' s', !subDef c1 c 1 ∧ !remDef b c1 2 ∧ !divDef c' c1 2 ∧
      !seqConsDef s' s b ∧ !pairDef u s' c'))”

/-- Single step of internal dyadic unranking on paired state `⟪s, c⟫`: appends `(c - 1) % 2` to `s` and replaces `c` with `(c - 1) / 2` while `c ≠ 0`. -/
noncomputable def wordUnrankStep (z : V) : V :=
  if π₂ z = 0 then z else ⟪π₁ z ⁀' ((π₂ z - 1) % 2), (π₂ z - 1) / 2⟫

/-- `PR.Construction` realizing `wordUnrankBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def wordUnrankConstruction : PR.Construction V wordUnrankBlueprint where
  zero := fun v => ⟪0, v 0⟫
  succ := fun _ _ z => wordUnrankStep z
  zero_defined := .mk fun _ => by simp [wordUnrankBlueprint]
  succ_defined := .mk fun v => by simp [wordUnrankBlueprint, wordUnrankStep]; by_cases hc : π₂ (v 1) = 0 <;> simp [hc]

/-- `t`-step iteration of `wordUnrankStep` starting from `⟪0, r⟫` in `V`. -/
noncomputable def wordUnrankIter (r t : V) : V := wordUnrankConstruction.result ![r] t
/-- Internal dyadic unranking `wordUnrankHFS r := π₁ (wordUnrankIter r r)` in `V`. -/
noncomputable def wordUnrankHFS (r : V) : V := π₁ (wordUnrankIter r r)
/-- `𝚺ᴬ₁` graph formula for `fun t r => wordUnrankIter r t`. -/
def wordUnrankIterDef : 𝚺ᴬ₁.Semisentence 3 := wordUnrankBlueprint.resultDef
instance wordUnrankIter_defined : 𝚺ᴬ₁-Function₂[V] (fun t r => wordUnrankIter r t) via wordUnrankIterDef :=
  .mk fun _ => by simp [wordUnrankIterDef, wordUnrankConstruction.result_defined_iff]; rfl
/-- Argument-reordered `𝚺ᴬ₁` graph formula for `wordUnrankIter` (`(out, r, t)`). -/
def wordUnrankIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := wordUnrankIterDef.rew (Rew.subst ![#0, #2, #1])
instance wordUnrankIter_ordered_defined : 𝚺ᴬ₁-Function₂[V] wordUnrankIter via wordUnrankIterOrderedDef :=
  .mk fun _ => by simp [wordUnrankIterOrderedDef]
instance wordUnrankIter_definable : 𝚺ᴬ₁-Function₂[V] wordUnrankIter := wordUnrankIter_ordered_defined.to_definable

/-- `𝚺ᴬ₁` graph formula for `wordUnrankHFS`. -/
def wordUnrankHFSDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “w r. ∃ z, !wordUnrankIterDef z r r ∧ !pi₁Def w z”
/-- Semantic characterization of `wordUnrankHFSDef` as `w = wordUnrankHFS r` in `V`. -/
@[simp] theorem wordUnrankHFSDef_eval (w r : V) : wordUnrankHFSDef.val.Evalb ![w, r] ↔ w = wordUnrankHFS r := by
  simp [wordUnrankHFSDef, wordUnrankHFS]
instance wordUnrankHFS_defined : 𝚺ᴬ₁-Function₁[V] wordUnrankHFS via wordUnrankHFSDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_two v]; exact wordUnrankHFSDef_eval _ _
instance wordUnrankHFS_definable : 𝚺ᴬ₁-Function₁[V] wordUnrankHFS := wordUnrankHFS_defined.to_definable

/-- Base case: `wordRankPrefix y 0 = 0`. -/
@[simp] theorem wordRankPrefix_zero (y : V) : wordRankPrefix y 0 = 0 := by simp [wordRankPrefix, wordRankConstruction]
/-- Step law: `wordRankPrefix y (k + 1) = 2^k * (znth y k + 1) + wordRankPrefix y k`. -/
@[simp] theorem wordRankPrefix_succ (y k : V) : wordRankPrefix y (k + 1) = Exp.exp k * (znth y k + 1) + wordRankPrefix y k := by
  simp [wordRankPrefix, wordRankConstruction]

/-- Append law for internal dyadic rank on valid HFS words: `wordRankHFS (s ⁀' b) = 2^(lh s) * (b + 1) + wordRankHFS s`. -/
theorem wordRankHFS_seqCons {s b : V} (hs : Word s) (hb : b < 2) :
    wordRankHFS (s ⁀' b) = Exp.exp (lh s) * (b + 1) + wordRankHFS s := by
  have happ : ∀ k, k ≤ lh s → wordRankPrefix (s ⁀' b) k = wordRankPrefix s k := by
    intro k; induction k using ISigma1.pi1_succ_induction
    · exact Definable.imp (pLe (var 0) (const _))
        (DefinableRel.comp DefinableRel.eq (DefinableFunction₂.comp (const _) (var 0)) (DefinableFunction₂.comp (const _) (var 0)))
    case zero => simp
    case succ k ih =>
      intro hk; have hlt := (lt_add_one k).trans_le hk
      rw [wordRankPrefix_succ, wordRankPrefix_succ, znth_append_old hs.1 hlt, ih hlt.le]
  simp only [wordRankHFS, norm_of_word hs, norm_of_word (hs.append hb), length_of_word hs, length_of_word (hs.append hb)]
  rw [hs.1.lh_seqCons, wordRankPrefix_succ, znth_append_last hs.1, happ (lh s) (le_refl _)]

private theorem wordRankPrefix_bounds {y : V} (hy : Word y) : ∀ k, k ≤ lh y →
    Exp.exp k ≤ wordRankPrefix y k + 1 ∧ wordRankPrefix y k + 1 < Exp.exp (k + 1) := by
  intro k; induction k using ISigma1.pi1_succ_induction
  · let v0 : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 1 → V => v 0) := var 0
    let w1 := DefinableFunction₂.comp (Γ := 𝚺) (F := (· + ·)) (DefinableFunction₂.comp (F := wordRankPrefix) (const y) v0) (const 1)
    exact Definable.imp (pLe v0 (const _))
      (Definable.and (pLe (DefinableFunction₁.comp v0) w1) (DefinableRel.comp DefinableRel.lt w1 (DefinableFunction₁.comp (DefinableFunction₂.comp v0 (const 1)))))
  case zero => intro _; simp
  case succ k ih =>
    intro hk; have hlt := (lt_add_one k).trans_le hk
    obtain ⟨hlo, hhi⟩ := ih hlt.le
    rw [exp_succ, two_mul] at hhi
    rw [wordRankPrefix_succ, exp_succ, exp_succ (k + 1), two_mul, two_mul, exp_succ, two_mul]
    rcases bit_cases (hy.2 k hlt) with h0 | h1
    · rw [h0]; simp only [zero_add, mul_one, add_assoc]
      exact ⟨add_le_add_right hlo _, (add_lt_add_right hhi _).trans_le (add_le_add_right (add_le_add_right le_self_add _) _)⟩
    · rw [h1, one_add_one_eq_two, mul_two, add_assoc]; exact ⟨le_self_add, add_lt_add_right hhi _⟩

/-- Internal dyadic length bracket in any `𝗜𝚺₁` model `V`: `2^(length x) ≤ wordRankHFS x + 1 < 2^(length x + 1)`. -/
theorem wordRankHFS_bounds (x : V) :
    Exp.exp (WordNormalization.length x) ≤ wordRankHFS x + 1 ∧ wordRankHFS x + 1 < Exp.exp (WordNormalization.length x + 1) :=
  wordRankPrefix_bounds (word_norm x) (lh (norm x)) (le_refl _)

/-- Strict length monotonicity of `wordRankHFS` in any `𝗜𝚺₁` model `V`. -/
theorem wordRankHFS_lt_of_length_lt {q y : V} (h : WordNormalization.length q < WordNormalization.length y) :
    wordRankHFS q < wordRankHFS y := by
  have hlt := (wordRankHFS_bounds q).2.trans_le ((exp_monotone_le.mpr (lt_iff_succ_le.mp h)).trans (wordRankHFS_bounds y).1)
  by_contra hge; exact not_lt_of_ge (add_le_add_left (not_lt.mp hge) 1) hlt

private theorem wordUnrankIter_inv (r t : V) :
    Word (π₁ (wordUnrankIter r t)) ∧
      Exp.exp (lh (π₁ (wordUnrankIter r t))) * π₂ (wordUnrankIter r t) + wordRankHFS (π₁ (wordUnrankIter r t)) = r ∧
      π₂ (wordUnrankIter r t) ≤ r - t := by
  induction t using ISigma1.sigma1_succ_induction
  · let hz : 𝚺ᴬ₁.DefinableFunction (fun v : Fin 1 → V => wordUnrankIter r (v 0)) := DefinableFunction₂.comp (const r) (var 0)
    let h1 := DefinableFunction₁.comp (Γ := 𝚺) (hF := pi₁_definable.of_zero) hz
    let h2 := DefinableFunction₁.comp (Γ := 𝚺) (hF := pi₂_definable.of_zero) hz
    exact Definable.and (DefinablePred.comp inferInstance h1)
      (Definable.and (DefinableRel.comp DefinableRel.eq (DefinableFunction₂.comp (DefinableFunction₂.comp (DefinableFunction₁.comp (DefinableFunction₁.comp h1)) h2) (DefinableFunction₁.comp h1)) (const r))
        (pLe h2 (DefinableFunction₂.comp (const r) (var 0))))
  case zero =>
    simp [wordUnrankIter, wordUnrankConstruction, wordRankHFS, word_zero, show lh (0 : V) = 0 by simpa [emptyset_def] using (lh_empty (V := V))]
  case succ t ih =>
    obtain ⟨hw, heq, hle⟩ := ih
    rw [show wordUnrankIter r (t + 1) = wordUnrankStep (wordUnrankIter r t) by simp [wordUnrankIter, wordUnrankConstruction], wordUnrankStep]
    set z := wordUnrankIter r t
    by_cases hc : π₂ z = 0
    · simp only [hc, ↓reduceIte]; exact ⟨hw, hc ▸ heq, Arithmetic.zero_le _⟩
    · let m := π₂ z - 1; have hb := mod_lt m Arithmetic.two_pos
      have hc_eq : 2 * (m / 2) + (m % 2 + 1) = π₂ z := by
        rw [← add_assoc, div_add_mod, sub_add_self_of_le (one_le_of_zero_lt _ (pos_iff_ne_zero.mpr hc))]
      simp only [hc, ↓reduceIte, pi₁_pair, pi₂_pair]
      refine ⟨hw.append hb, ?_, by rw [← Arithmetic.sub_sub]; exact (div_le _ _).trans (tsub_le_tsub_right hle 1)⟩
      rw [hw.1.lh_seqCons, wordRankHFS_seqCons hw hb, exp_succ, mul_comm 2 _, mul_assoc, ← add_assoc, ← mul_add, hc_eq, heq]

/-- Every output `wordUnrankHFS r` is a well-formed binary HFS `Word` in `V`. -/
theorem wordUnrankHFS_word (r : V) : Word (wordUnrankHFS r) := (wordUnrankIter_inv r r).1

/-- `wordRankHFS` is a left inverse of `wordUnrankHFS` in every `𝗜𝚺₁` model `V`. -/
@[simp] theorem wordRankHFS_wordUnrankHFS (r : V) : wordRankHFS (wordUnrankHFS r) = r := by
  obtain ⟨_, heq, hle⟩ := wordUnrankIter_inv r r
  have hc0 : π₂ (wordUnrankIter r r) = 0 := le_antisymm (by simpa using hle) (Arithmetic.zero_le _)
  rw [wordUnrankHFS]; simpa [hc0] using heq

private theorem bit_mismatch_lt {p a b : V} (ha : a < p + p) (hb : p ≤ b) : p * (0 + 1) + a < p * (1 + 1) + b := by
  rw [zero_add, mul_one, one_add_one_eq_two, mul_two]
  exact (add_assoc p p p ▸ add_lt_add_right ha p).trans_le (add_le_add_right hb (p + p))

/-- `wordRankHFS` is injective on well-formed binary HFS words in every `𝗜𝚺₁` model `V`
(proved by `Σ₁`-induction stripping bits from high index down to `0`). -/
theorem wordRankHFS_injective_on_words {u v : V} (hu : Word u) (hv : Word v) (h : wordRankHFS u = wordRankHFS v) : u = v := by
  have hlen : lh u = lh v := by
    rcases lt_trichotomy (lh u) (lh v) with hlt | heq | hgt
    · exact ((wordRankHFS_lt_of_length_lt (by simpa [hu, hv] using hlt)).ne h).elim
    · exact heq
    · exact ((wordRankHFS_lt_of_length_lt (by simpa [hu, hv] using hgt)).ne.symm h).elim
  have hpre0 : wordRankPrefix u (lh u) = wordRankPrefix v (lh u) := by simpa [wordRankHFS, hu, hv, ← hlen] using h
  suffices ∀ d, wordRankPrefix u (lh u - d) = wordRankPrefix v (lh u - d) ∧ ∀ i < lh u, lh u - d ≤ i → znth u i = znth v i by
    apply hu.1.lh_ext hv.1 hlen; intro i a b ha hb
    exact hu.1.znth_eq_of_mem ha ▸ hv.1.znth_eq_of_mem hb ▸ (this (lh u)).2 i (hu.1.lt_lh_of_mem ha) (by simp)
  intro d; induction d using ISigma1.sigma1_succ_induction
  · let sub : 𝚺ᴬ₁.DefinableFunction (fun x : Fin 1 → V => lh u - x 0) := DefinableFunction₂.comp (const (lh u)) (var 0)
    exact Definable.and (DefinableRel.comp DefinableRel.eq (DefinableFunction₂.comp (const u) sub) (DefinableFunction₂.comp (const v) sub))
      (Definable.arithmetic_ball_lt (const (lh u))
        (Definable.imp (pLe (DefinableFunction₂.comp (const (lh u)) (var 1)) (var 0))
          (DefinableRel.comp DefinableRel.eq (DefinableFunction₂.comp (const u) (var 0)) (DefinableFunction₂.comp (const v) (var 0)))))
  case zero => exact ⟨by simpa using hpre0, fun _ hi hge => (not_lt_of_ge (by simpa using hge) hi).elim⟩
  case succ d ih =>
    by_cases hd : lh u ≤ d
    · rw [sub_spec_of_le hd] at ih; rw [sub_spec_of_le (le_trans hd le_self_add)]; exact ih
    · set k := lh u - (d + 1)
      have hk_succ : k + 1 = lh u - d := by simpa [k] using sub_succ_add_succ (not_le.mp hd) 0
      have hlt := (lt_add_one k).trans_le (hk_succ ▸ Arithmetic.sub_le_self _ _)
      have heq := hk_succ.symm ▸ ih.1
      obtain ⟨hlou, hhiu⟩ := wordRankPrefix_bounds hu k hlt.le
      obtain ⟨hlov, hhiv⟩ := wordRankPrefix_bounds hv k (hlen ▸ hlt.le)
      rw [exp_succ, two_mul] at hhiu hhiv
      rw [wordRankPrefix_succ, wordRankPrefix_succ] at heq
      have heq1 := congrArg (· + 1) heq; simp only [add_assoc] at heq1
      have hzk : znth u k = znth v k := by
        rcases bit_cases (hu.2 k hlt) with hu0 | hu1 <;> rcases bit_cases (hv.2 k (hlen ▸ hlt)) with hv0 | hv1
        · exact hu0.trans hv0.symm
        · exact ((bit_mismatch_lt hhiu hlov).ne (by rwa [hu0, hv1] at heq1)).elim
        · exact ((bit_mismatch_lt hhiv hlou).ne.symm (by rwa [hu1, hv0] at heq1)).elim
        · exact hu1.trans hv1.symm
      exact ⟨add_left_cancel (hzk ▸ heq), fun i hi hki => (lt_or_eq_of_le hki).elim (fun hik => ih.2 i hi (hk_succ ▸ lt_iff_succ_le.mp hik)) (· ▸ hzk)⟩

/-- `wordUnrankHFS (wordRankHFS x) = norm x` for every `x : V`. -/
@[simp] theorem wordUnrankHFS_wordRankHFS (x : V) : wordUnrankHFS (wordRankHFS x) = norm x := by
  apply wordRankHFS_injective_on_words (wordUnrankHFS_word _) (word_norm x)
  rw [wordRankHFS_wordUnrankHFS]; simp [wordRankHFS, WordNormalization.length]

/-- On `Nat`, `wordRankHFS (encodeWordNat w)` equals `wordRank w`. -/
@[simp] theorem wordRankHFS_encodeWordNat (w : List Bool) : (wordRankHFS (encodeWordNat w : Nat) : Nat) = wordRank w := by
  induction w using List.reverseRecOn with
  | nil => simp [encodeWordNat, encodeSeqNat, wordRank, wordRankHFS, WordNormalization.length, lh_zero_nat]
  | append_singleton xs b ih =>
      have henc : encodeWordNat (xs ++ [b]) = (encodeWordNat xs ⁀' (if b then 1 else 0) : Nat) := by
        simp only [encodeWordNat_eq, encodeWord, encodeFrom_append]; rfl
      have hlh : (lh (encodeWordNat xs : Nat) : Nat) = xs.length := by simpa [encodeWordNat_eq] using encodeWord_length (V := Nat) xs
      rw [henc, wordRankHFS_seqCons (encodeWordNat_eq xs ▸ encodeWord_word xs) (by cases b <;> decide), ih, hlh, exp_nat_eq_two_pow, wordRank_snoc]; cases b <;> rfl

/-- `Σ₁`-absoluteness transfer: `wordRankHFS (encodeWord (V := V) w) = (wordRank w : V)` in any `𝗜𝚺₁` model `V`. -/
theorem wordRankHFS_encodeWord_cast (w : List Bool) : wordRankHFS (encodeWord (V := V) w) = (wordRank w : V) := by
  rw [← encodeWordNat_cast]; simpa [wordRankHFS_encodeWordNat] using (abs1 V wordRankHFS_defined wordRankHFS_defined ![encodeWordNat w]).symm

/-- On `Nat`, `wordUnrankHFS r` equals `encodeWordNat (wordUnrank r)`. -/
@[simp] theorem wordUnrankHFS_nat (r : Nat) : (wordUnrankHFS (r : Nat) : Nat) = encodeWordNat (wordUnrank r) := by
  have h1 : wordRankHFS (V := Nat) (encodeWordNat (wordUnrank r)) = r := by rw [wordRankHFS_encodeWordNat, wordRank_wordUnrank]
  simpa [encodeWordNat_eq] using (congrArg (wordUnrankHFS (V := Nat)) h1).symm

/-- `Σ₁`-absoluteness transfer: `wordUnrankHFS (r : V) = encodeWord (V := V) (wordUnrank r)` in any `𝗜𝚺₁` model `V`. -/
theorem wordUnrankHFS_natCast (r : Nat) : wordUnrankHFS (r : V) = encodeWord (V := V) (wordUnrank r) := by
  simpa [wordUnrankHFS_nat] using (abs1 V wordUnrankHFS_defined wordUnrankHFS_defined ![r]).symm

end ArithmeticDyadicRank

end PNP.HFSWordTable
