import PNP.NumericFormulaOperations

/-! A numerical validity test for finite rewriting descriptors. It rejects
short/long bound lists and malformed or wrong-scope replacement codes, and is
proved equivalent to the typed descriptor contract on exact-length lists. -/
set_option maxHeartbeats 1500000

namespace PNP.NumericFormulaDescriptors
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax NumericFormulaOperations
attribute [local primrec] Primrec.and

/-- Every replacement must be a canonical term of the target scope. -/
def termsOk (m : Nat) (l : List Nat) : Bool :=
  l.foldr (fun e ok => decide (termEntry (ζ := Nat) m e=e+1) && ok) true

@[primrec] theorem termsOk_primrec : Primrec₂ termsOk :=
  Primrec.list_foldr (f := fun s : Nat × List Nat => s.2) (g := fun _ => true)
    (h := fun s (p : Nat × Bool) => decide (termEntry (ζ := Nat) s.1 p.1=p.1+1) && p.2)
    Primrec.snd (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp
      ((Primrec.eq.comp ((primrec_termEntry (ζ := Nat)).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))).decide)
      (Primrec.snd.comp Primrec.snd)))

theorem termsOk_iff (m : Nat) (l : List Nat) : termsOk m l=true ↔
    ∀ e∈l, termEntry (ζ := Nat) m e=e+1 := by
  induction l with
  | nil => simp [termsOk]
  | cons e l ih => simp [termsOk, ← ih, termsOk]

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

def descriptorOk (n m : Nat) (d : Descriptor) : Bool :=
  decide (d.1.length=n) && termsOk m d.1 && termsOk m d.2.1

@[primrec] theorem descriptorOk_primrec : Primrec fun s : Nat × Nat × Descriptor =>
    descriptorOk s.1 s.2.1 s.2.2 := by
  unfold descriptorOk
  exact Primrec.and.comp (Primrec.and.comp
    ((Primrec.eq.comp (by primrec) (by primrec)).decide)
    (termsOk_primrec.comp (by primrec) (by primrec)))
    (termsOk_primrec.comp (by primrec) (by primrec))

theorem descriptorOk_iff (n m : Nat) (d : Descriptor) : descriptorOk n m d=true ↔
    d.1.length=n ∧
    (∀ e∈d.1, ∃ t : Semiterm ℒₒᵣ Nat m, encode t=e) ∧
    (∀ e∈d.2.1, ∃ t : Semiterm ℒₒᵣ Nat m, encode t=e) := by
  simp [descriptorOk,termsOk_iff,termEntry_canonical_iff,and_assoc]

private theorem getD_mem (l : List Nat) (i : Nat) (hi : i<l.length) : l.getD i 0∈l := by
  rw [List.getD_eq_getElem _ 0 hi]
  exact List.getElem_mem hi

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

theorem descriptorOk_iff_good (n m : Nat) (d : Descriptor) :
    descriptorOk n m d=true ↔ d.1.length=n ∧ GoodDesc n m d := by
  constructor
  · intro h
    exact ⟨((descriptorOk_iff n m d).mp h).1, descriptorOk_good h⟩
  · rintro ⟨hlen,h⟩
    exact descriptorOk_of_good hlen h

theorem descriptorOk_underBinder {n m : Nat} {d : Descriptor}
    (h : descriptorOk n m d=true) : descriptorOk (n+1) (m+1) (underBinder d)=true := by
  obtain ⟨hlen,hgood⟩ := (descriptorOk_iff_good n m d).mp h
  exact descriptorOk_of_good (by simp [underBinder,hlen]) hgood.underBinder

/-- Arbitrary numerical descriptors receive an explicit rejection policy. -/
def checkedRewriteParsed (n m : Nat) (d : Descriptor) (e : Nat) : Nat :=
  if descriptorOk n m d then rewriteParsed n d e else 0

@[primrec] theorem checkedRewriteParsed_primrec : Primrec fun s : (Nat × Nat × Descriptor) × Nat =>
    checkedRewriteParsed s.1.1 s.1.2.1 s.1.2.2 s.2 := by
  have hd : Primrec fun s : (Nat × Nat × Descriptor) × Nat => descriptorOk s.1.1 s.1.2.1 s.1.2.2 :=
    descriptorOk_primrec.comp Primrec.fst
  have hr : Primrec fun s : (Nat × Nat × Descriptor) × Nat => rewriteParsed s.1.1 s.1.2.2 s.2 :=
    rewriteParsed_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  exact Primrec.ite (Primrec.eq.comp hd (Primrec.const true)) hr (Primrec.const 0)

theorem checkedRewriteParsed_eq {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (d : Descriptor)
    (hlen : d.1.length=n) (hb : ∀ i : Fin n, bound d i=encode (ω #i))
    (hf : ∀ i : Nat, free d i=encode (ω &i)) (e : Nat) :
    checkedRewriteParsed n m d e=
      encode ((ofNat n e : Option (Semiformulaᵢ ℒₒᵣ Nat n)).map (ω ▹ ·)) := by
  have hv := descriptorOk_of_good hlen (show GoodDesc n m d from ⟨ω,hb,hf⟩)
  simpa [checkedRewriteParsed,hv] using rewriteParsed_eq ω d hb hf e

@[simp] theorem checkedRewriteParsed_invalid (n m : Nat) (d : Descriptor) (e : Nat)
    (h : descriptorOk n m d=false) : checkedRewriteParsed n m d e=0 := by
  simp [checkedRewriteParsed,h]

@[simp] theorem checkedRewriteParsed_malformed (n m : Nat) (d : Descriptor) (e : Nat)
    (h : ofNat (ξ := Nat) n e=none) : checkedRewriteParsed n m d e=0 := by
  simp [checkedRewriteParsed,rewriteParsed,normalized,h]

/-- Every descriptor generated by the existing LJ operations passes the new
scope test; no stronger rejection is imposed on any parsed typed rule. -/
theorem shiftDesc_ok (n k : Nat) : descriptorOk n n (shiftDesc n k)=true :=
  descriptorOk_of_good (by simp [shiftDesc,identityBounds]) (shiftDesc_good n k)

theorem substDesc_ok {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) :
    descriptorOk n m (substDesc (List.ofFn fun i => encode (v i)))=true :=
  descriptorOk_of_good (by simp [substDesc]) (substDesc_good v)

theorem openDesc_ok (n : Nat) : descriptorOk (n+1) n (openDesc n)=true :=
  descriptorOk_of_good (by simp [openDesc]) (openDesc_good n)

theorem fixDesc_ok (n : Nat) : descriptorOk n (n+1) (fixDesc n)=true :=
  descriptorOk_of_good (by simp [fixDesc,identityBounds]) (fixDesc_good n)

theorem rewriteOneDesc_ok {n : Nat} (u : Semiterm ℒₒᵣ Nat n) :
    descriptorOk n n (rewriteOneDesc n (encode u))=true :=
  descriptorOk_of_good (by simp [rewriteOneDesc,identityBounds]) (rewriteOneDesc_good u)

end PNP.NumericFormulaDescriptors
