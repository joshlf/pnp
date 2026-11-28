import PNP.NumericFormulaOperations

/-!
# Primitive Recursive Validation for Formula Rewriting Descriptors

`PNP.NumericFormulaOperations.GoodDesc n m d` characterizes semantically valid
rewriting descriptors (`Descriptor := List Nat × List Nat × Nat`) by the
existence of a typed rewriting `ω : Rew ℒₒᵣ Nat n Nat m`.

This module supplies its executable, primitive recursive Boolean counterpart
`descriptorOk n m d`, which verifies that:
- the bound-variable replacement list has exact length `n`, and
- every stored bound and free replacement code is a canonical `Semiterm ℒₒᵣ Nat m`
  code (`termEntry m e = e + 1`).

## Main Results

- `descriptorOk_iff_good`: `descriptorOk n m d = true` if and only if
  `d.1.length = n ∧ GoodDesc n m d`.
- `descriptorOk_underBinder`: validity is preserved when descending under a
  binder (`underBinder`).
- `checkedRewriteParsed`: wraps `rewriteParsed` with an explicit rejection
  policy (`0`) for invalid descriptors, proved primitive recursive and exact on
  valid descriptors (`checkedRewriteParsed_eq`).
- `shiftDesc_ok`, `substDesc_ok`, `openDesc_ok`, `fixDesc_ok`, and
  `rewriteOneDesc_ok`: all five built-in LJ rule descriptors pass `descriptorOk`.
-/
set_option maxHeartbeats 1500000

namespace PNP.NumericFormulaDescriptors
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax NumericFormulaOperations
attribute [local primrec] Primrec.and

/-- Checks that every code `e` in `l` is a canonical encoded `Semiterm ℒₒᵣ Nat m`
(i.e. decoding `e` at scope `m` succeeds and re-encodes back to `e`). -/
def termsOk (m : Nat) (l : List Nat) : Bool :=
  l.foldr (fun e ok => decide (termEntry (ζ := Nat) m e=e+1) && ok) true

/-- `termsOk` is primitive recursive in target scope `m` and term-code list `l`. -/
@[primrec] theorem termsOk_primrec : Primrec₂ termsOk :=
  Primrec.list_foldr (f := fun s : Nat × List Nat => s.2) (g := fun _ => true)
    (h := fun s (p : Nat × Bool) => decide (termEntry (ζ := Nat) s.1 p.1=p.1+1) && p.2)
    Primrec.snd (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp
      ((Primrec.eq.comp ((primrec_termEntry (ζ := Nat)).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))).decide)
      (Primrec.snd.comp Primrec.snd)))

/-- `termsOk m l = true` iff every element `e ∈ l` satisfies
`termEntry m e = e + 1`. -/
theorem termsOk_iff (m : Nat) (l : List Nat) : termsOk m l=true ↔
    ∀ e∈l, termEntry (ζ := Nat) m e=e+1 := by
  induction l with
  | nil => simp [termsOk]
  | cons e l ih => simp [termsOk, ← ih, termsOk]

/-- `termEntry m e = e + 1` holds iff `e` is the canonical Gödel code of some
`Semiterm ℒₒᵣ Nat m`. -/
theorem termEntry_canonical_iff (m e : Nat) :
    termEntry (ζ := Nat) m e=e+1 ↔ ∃ t : Semiterm ℒₒᵣ Nat m, encode t=e := by
  constructor
  · intro h
    cases ht : (decode e : Option (Semiterm ℒₒᵣ Nat m)) with
    | none => simp [termEntry,ht] at h
    | some t =>
      refine ⟨t, ?_⟩
      simpa [termEntry,ht] using h
  · rintro ⟨t,rfl⟩
    simp [termEntry]

/-- Decides whether descriptor `d` is valid from source scope `n` to target
scope `m`: its bound-replacement list must have length `n`, and both its bound
list and free prefix must consist of canonical `Semiterm ℒₒᵣ Nat m` codes. -/
def descriptorOk (n m : Nat) (d : Descriptor) : Bool :=
  decide (d.1.length=n) && termsOk m d.1 && termsOk m d.2.1

/-- `descriptorOk` is primitive recursive in `(n, m, d)`. -/
@[primrec] theorem descriptorOk_primrec : Primrec fun s : Nat × Nat × Descriptor =>
    descriptorOk s.1 s.2.1 s.2.2 := by
  unfold descriptorOk
  exact Primrec.and.comp (Primrec.and.comp
    ((Primrec.eq.comp (by primrec) (by primrec)).decide)
    (termsOk_primrec.comp (by primrec) (by primrec)))
    (termsOk_primrec.comp (by primrec) (by primrec))

/-- Expands `descriptorOk n m d = true` into the exact length check and
canonical-term conditions on `d.1` and `d.2.1`. -/
theorem descriptorOk_iff (n m : Nat) (d : Descriptor) : descriptorOk n m d=true ↔
    d.1.length=n ∧
    (∀ e∈d.1, ∃ t : Semiterm ℒₒᵣ Nat m, encode t=e) ∧
    (∀ e∈d.2.1, ∃ t : Semiterm ℒₒᵣ Nat m, encode t=e) := by
  simp [descriptorOk,termsOk_iff,termEntry_canonical_iff,and_assoc]

private theorem getD_mem (l : List Nat) (i : Nat) (hi : i<l.length) : l.getD i 0∈l := by
  rw [List.getD_eq_getElem _ 0 hi]
  exact List.getElem_mem hi

/-- Soundness: every descriptor passing `descriptorOk n m d` satisfies
`GoodDesc n m d`. -/
theorem descriptorOk_good {n m : Nat} {d : Descriptor} (h : descriptorOk n m d=true) :
    GoodDesc n m d := by
  classical
  obtain ⟨hlen,hb,hf⟩ := (descriptorOk_iff n m d).mp h
  have hb' : ∀ i : Fin n, ∃ t : Semiterm ℒₒᵣ Nat m, encode t=bound d i := by
    intro i
    exact hb _ (getD_mem d.1 i (by simp [hlen]))
  have hf' : ∀ i : Nat, ∃ t : Semiterm ℒₒᵣ Nat m, encode t=free d i := by
    intro i
    by_cases hi : i<d.2.1.length
    · simpa [free,hi] using hf _ (getD_mem d.2.1 i hi)
    · exact ⟨&(i-d.2.1.length+d.2.2), by simp [free,hi]⟩
  choose bv hbv using hb'
  choose fv hfv using hf'
  refine ⟨Rew.bind bv fv, ?_, ?_⟩
  · intro i; simpa using (hbv i).symm
  · intro i; simpa using (hfv i).symm

/-- Completeness on exact-length bound lists: if `d.1.length = n` and
`GoodDesc n m d`, then `descriptorOk n m d = true`. -/
theorem descriptorOk_of_good {n m : Nat} {d : Descriptor} (hlen : d.1.length=n)
    (h : GoodDesc n m d) : descriptorOk n m d=true := by
  obtain ⟨ω,hb,hf⟩ := h
  apply (descriptorOk_iff n m d).mpr
  refine ⟨hlen, ?_, ?_⟩
  · intro e he
    obtain ⟨i,hi,hie⟩ := List.getElem_of_mem he
    have hi' : i<n := by simpa [hlen] using hi
    refine ⟨ω #⟨i,hi'⟩, ?_⟩
    rw [← hb ⟨i,hi'⟩]
    exact (List.getD_eq_getElem _ 0 hi).trans hie
  · intro e he
    obtain ⟨i,hi,hie⟩ := List.getElem_of_mem he
    refine ⟨ω &i, ?_⟩
    rw [← hf i]
    simp only [free,hi,↓reduceIte]
    exact (List.getD_eq_getElem _ 0 hi).trans hie

/-- Exact characterization of `descriptorOk n m d = true` as exact bound-list
length combined with `GoodDesc n m d`. -/
theorem descriptorOk_iff_good (n m : Nat) (d : Descriptor) :
    descriptorOk n m d=true ↔ d.1.length=n ∧ GoodDesc n m d := by
  constructor
  · intro h
    exact ⟨((descriptorOk_iff n m d).mp h).1, descriptorOk_good h⟩
  · rintro ⟨hlen,h⟩
    exact descriptorOk_of_good hlen h

/-- `descriptorOk` is preserved when descending under a quantifier binder. -/
theorem descriptorOk_underBinder {n m : Nat} {d : Descriptor}
    (h : descriptorOk n m d=true) : descriptorOk (n+1) (m+1) (underBinder d)=true := by
  obtain ⟨hlen,hgood⟩ := (descriptorOk_iff_good n m d).mp h
  exact descriptorOk_of_good (by simp [underBinder,hlen]) hgood.underBinder

/-- Formula rewriting guarded by `descriptorOk n m d`: returns `0` whenever the
descriptor is invalid or `e` fails to parse at scope `n`. -/
def checkedRewriteParsed (n m : Nat) (d : Descriptor) (e : Nat) : Nat :=
  if descriptorOk n m d then rewriteParsed n d e else 0

/-- `checkedRewriteParsed` is primitive recursive in `((n, m, d), e)`. -/
@[primrec] theorem checkedRewriteParsed_primrec : Primrec fun s : (Nat × Nat × Descriptor) × Nat =>
    checkedRewriteParsed s.1.1 s.1.2.1 s.1.2.2 s.2 := by
  have hd : Primrec fun s : (Nat × Nat × Descriptor) × Nat => descriptorOk s.1.1 s.1.2.1 s.1.2.2 :=
    descriptorOk_primrec.comp Primrec.fst
  have hr : Primrec fun s : (Nat × Nat × Descriptor) × Nat => rewriteParsed s.1.1 s.1.2.2 s.2 :=
    rewriteParsed_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp hd (Primrec.const true)) hr (Primrec.const 0)

/-- On an exact-length descriptor presenting `ω`, `checkedRewriteParsed n m d e`
agrees with parsing `e` at scope `n` and applying `ω ▹ ·`. -/
theorem checkedRewriteParsed_eq {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (d : Descriptor)
    (hlen : d.1.length=n) (hb : ∀ i : Fin n, bound d i=encode (ω #i))
    (hf : ∀ i : Nat, free d i=encode (ω &i)) (e : Nat) :
    checkedRewriteParsed n m d e=
      encode ((ofNat n e : Option (Semiformulaᵢ ℒₒᵣ Nat n)).map (ω ▹ ·)) := by
  have hv := descriptorOk_of_good hlen (show GoodDesc n m d from ⟨ω,hb,hf⟩)
  simpa [checkedRewriteParsed,hv] using rewriteParsed_eq ω d hb hf e

/-- Any descriptor failing `descriptorOk n m d` makes `checkedRewriteParsed`
return `0`. -/
@[simp] theorem checkedRewriteParsed_invalid (n m : Nat) (d : Descriptor) (e : Nat)
    (h : descriptorOk n m d=false) : checkedRewriteParsed n m d e=0 := by
  simp [checkedRewriteParsed,h]

/-- Any code `e` that fails to parse as a `Semiformulaᵢ ℒₒᵣ Nat n` makes
`checkedRewriteParsed` return `0`. -/
@[simp] theorem checkedRewriteParsed_malformed (n m : Nat) (d : Descriptor) (e : Nat)
    (h : ofNat (ξ := Nat) n e=none) : checkedRewriteParsed n m d e=0 := by
  simp [checkedRewriteParsed,rewriteParsed,normalized,h]

/-- The free-variable shift descriptor `shiftDesc n k` passes `descriptorOk`. -/
theorem shiftDesc_ok (n k : Nat) : descriptorOk n n (shiftDesc n k)=true :=
  descriptorOk_of_good (by simp [shiftDesc,identityBounds]) (shiftDesc_good n k)

/-- Every encoded simultaneous-substitution descriptor `substDesc` passes
`descriptorOk`. -/
theorem substDesc_ok {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) :
    descriptorOk n m (substDesc (List.ofFn fun i => encode (v i)))=true :=
  descriptorOk_of_good (by simp [substDesc]) (substDesc_good v)

/-- The binder-opening descriptor `openDesc n` passes `descriptorOk`. -/
theorem openDesc_ok (n : Nat) : descriptorOk (n+1) n (openDesc n)=true :=
  descriptorOk_of_good (by simp [openDesc]) (openDesc_good n)

/-- The free-variable-closing descriptor `fixDesc n` passes `descriptorOk`. -/
theorem fixDesc_ok (n : Nat) : descriptorOk n (n+1) (fixDesc n)=true :=
  descriptorOk_of_good (by simp [fixDesc,identityBounds]) (fixDesc_good n)

/-- Every encoded single-variable replacement descriptor `rewriteOneDesc` passes
`descriptorOk`. -/
theorem rewriteOneDesc_ok {n : Nat} (u : Semiterm ℒₒᵣ Nat n) :
    descriptorOk n n (rewriteOneDesc n (encode u))=true :=
  descriptorOk_of_good (by simp [rewriteOneDesc,identityBounds]) (rewriteOneDesc_good u)

end PNP.NumericFormulaDescriptors
