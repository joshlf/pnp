import PNP.SelectedDispatchCandidate

/-! Exact-count transport through a finite set of empty source ports. The
candidate's named renderer is used literally. This theorem applies to library
call blocks; bridge blocks may patch nonempty rows and need direct path proofs. -/
namespace PNP.BinaryFinitePortAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.SelectedDispatchCandidate
set_option maxHeartbeats 4000000

/-- Rendering a reference list produces globally addressed instruction rows. -/
def renderRow (bs : List Block) (refs : List Ref) : Row :=
  refs.map fun r => (address bs r.1+r.2.1,r.2.2)

def patchAll (bs : List Block) (changes : List Patch) (p : Program) : Program :=
  changes.foldl (fun p change => p.set change.1 (renderRow bs change.2)) p

@[simp] theorem patchAll_length (bs : List Block) (changes : List Patch) (p : Program) :
    (patchAll bs changes p).length=p.length := by
  induction changes generalizing p with
  | nil => rfl
  | cons c changes ih => simpa only [patchAll,List.foldl_cons,List.length_set] using
      (ih (p.set c.1 (renderRow bs c.2)))

@[simp] theorem render_length (bs : List Block) (b : Block) :
    (render bs b).length=b.body.length := by
  change (patchAll bs b.patches (relocate (address bs b.name) b.body)).length=_
  simp

/-- Rows not named by any patch are unchanged. -/
theorem patchAll_get_unchanged (bs : List Block) (changes : List Patch) (p : Program)
    (q : Nat) (hne : ∀ c∈changes, q≠c.1) :
    (patchAll bs changes p)[q]?=p[q]? := by
  induction changes generalizing p with
  | nil => rfl
  | cons c changes ih =>
    change (patchAll bs changes (p.set c.1 (renderRow bs c.2)))[q]?=_
    rw [ih _ (by intro d hd; exact hne d (by simp [hd]))]
    exact List.getElem?_set_ne (Ne.symm (hne c (by simp)))

/-- The last patch of a row installs its continuation verbatim. Earlier patches
may target other ports; the suffix must leave this row alone. -/
theorem patchAll_get_at (bs : List Block) (front back : List Patch) (p : Program)
    (q : Nat) (refs : List Ref) (hq : q<p.length)
    (hback : ∀ c∈back, q≠c.1) :
    (patchAll bs (front++(q,refs)::back) p)[q]?=some (renderRow bs refs) := by
  unfold patchAll
  rw [List.foldl_append]
  change (patchAll bs back ((patchAll bs front p).set q (renderRow bs refs)))[q]?=_
  rw [patchAll_get_unchanged bs back _ q hback]
  exact List.getElem?_set_self (by simpa using hq)

/-- Every patched source row is empty. This is deliberately not required of
bridge blocks, whose complete paths are proved directly. -/
def EmptyPorts (b : Block) : Prop := ∀ c∈b.patches, b.body[c.1]?=some []

def embedded (bs : List Block) (pre : Program) (b : Block) (post : Program) : Program :=
  pre++(render bs b++post)

@[simp] theorem embedded_length (bs : List Block) (pre : Program) (b : Block) (post : Program) :
    (embedded bs pre b post).length=pre.length+b.body.length+post.length := by
  simp [embedded,Nat.add_assoc]

theorem lookup_render_unchanged (bs : List Block) (b : Block) (q : Nat) (a : Symbol)
    (hne : ∀ c∈b.patches,q≠c.1) :
    lookup (render bs b) q a=(lookup b.body q a).map (relocateInstruction (address bs b.name)) := by
  unfold lookup
  change ((patchAll bs b.patches (relocate (address bs b.name) b.body))[q]?.bind _) = _
  rw [patchAll_get_unchanged bs b.patches _ q hne]
  simp only [relocate,List.getElem?_map,Option.bind_map,Option.map_bind,Function.comp_def]

/-- Lookup inside a rendered block needs only its prefix's actual size, not
any assumption about the contents of the other blocks. -/
theorem lookup_embedded (bs : List Block) (pre : Program) (b : Block) (post : Program)
    (q : Nat) (a : Symbol) (hq : q<b.body.length) :
    lookup (embedded bs pre b post) (pre.length+q) a=lookup (render bs b) q a := by
  unfold embedded lookup
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hq)]

/-- Every successful library step is preserved after all empty-port patches. -/
theorem step_embedded (bs : List Block) (pre : Program) (b : Block) (post : Program)
    (hoffset : pre.length=address bs b.name) (hempty : EmptyPorts b)
    {c d : Config} (h : step b.body c=some d) :
    step (embedded bs pre b post) (shiftConfig (address bs b.name) c)=
      some (shiftConfig (address bs b.name) d) := by
  unfold step at h
  obtain ⟨ins,hl,hs⟩ := Option.bind_eq_some_iff.mp h
  have hq := lookup_label_lt hl
  have hne : ∀ change∈b.patches,c.1≠change.1 := by
    intro change hchange heq
    have hz := hempty change hchange
    simp [lookup,heq,hz] at hl
  have hi : ins.1<b.body.length := by
    by_contra hn
    simp [hn] at hs
  simp only [hi,↓reduceIte] at hs
  obtain ⟨t,ht,he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  have hn : address bs b.name+ins.1<(embedded bs pre b post).length := by
    rw [embedded_length,hoffset]
    omega
  have hl' := lookup_embedded bs pre b post c.1 c.2.2.1 hq
  rw [hoffset,lookup_render_unchanged bs b c.1 c.2.2.1 hne,hl] at hl'
  simp only [step,shiftConfig,hl',Option.map_some,Option.bind_some,relocateInstruction,
    hn,↓reduceIte,ht]

theorem executes_embedded (bs : List Block) (pre : Program) (b : Block) (post : Program)
    (hoffset : pre.length=address bs b.name) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step (embedded bs pre b post))
      (shiftConfig (address bs b.name) c) t (shiftConfig (address bs b.name) d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_embedded bs pre b post hoffset hempty hs) ih

/-- Physical execution of an installed continuation, regardless of whether
its source row was empty. All successor validity and action costs are explicit. -/
theorem step_row (bs : List Block) (pre : Program) (b : Block) (post : Program)
    (q : Nat) (t t' : TapeData) (ins : Instruction) (hq : q<b.body.length)
    (hl : lookup (render bs b) q t.2.1=some ins)
    (hn : ins.1<(embedded bs pre b post).length) (ha : action ins.2 t=some t') :
    step (embedded bs pre b post) (pre.length+q,t)=some (ins.1,t') := by
  simp only [step,lookup_embedded bs pre b post q t.2.1 hq,hl,Option.bind_some,
    hn,↓reduceIte,ha,Option.map_some]

/-- Sum of actual source block lengths before a block. -/
def offset (pre : List Block) : Nat := (pre.map fun b => b.body.length).sum

@[simp] theorem rendered_length (bs pre : List Block) :
    (pre.flatMap (render bs)).length=offset pre := by
  induction pre with
  | nil => rfl
  | cons b pre ih => simp [List.flatMap_cons,ih,offset]

/-- Distinct names before a block make its name-based address its true offset. -/
theorem address_at (pre : List Block) (b : Block) (post : List Block)
    (hfresh : ∀ a∈pre,a.name≠b.name) :
    address (pre++b::post) b.name=offset pre := by
  induction pre with
  | nil => simp [address,offset]
  | cons a pre ih =>
    have hne := hfresh a (by simp)
    have ht := ih (by intro x hx; exact hfresh x (by simp [hx]))
    simpa [address,offset,hne,Nat.add_assoc] using congrArg (a.body.length+·) ht

/-- The blockwise flattened table has this exact prefix/body/suffix split. -/
theorem table_split (bs pre : List Block) (b : Block) (post : List Block)
    (hbs : bs=pre++b::post) :
    bs.flatMap (render bs)=embedded bs (pre.flatMap (render bs)) b (post.flatMap (render bs)) := by
  subst bs
  simp only [List.flatMap_append,List.flatMap_cons,embedded]

/-- Practical whole-table transport API. No bridge-patch emptiness is assumed;
only the supplied library call block needs empty ports. -/
theorem executes_table (bs pre : List Block) (b : Block) (post : List Block)
    (hbs : bs=pre++b::post) (hfresh : ∀ a∈pre,a.name≠b.name) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step (bs.flatMap (render bs)))
      (shiftConfig (address bs b.name) c) t (shiftConfig (address bs b.name) d) := by
  rw [table_split bs pre b post hbs]
  apply executes_embedded bs _ b _ _ hempty h
  rw [rendered_length,hbs,address_at pre b post hfresh]

/-- Whole-table lookup also applies to bridge rows proved directly. -/
theorem lookup_table (bs pre : List Block) (b : Block) (post : List Block)
    (hbs : bs=pre++b::post) (hfresh : ∀ a∈pre,a.name≠b.name)
    (q : Nat) (a : Symbol) (hq : q<b.body.length) :
    lookup (bs.flatMap (render bs)) (address bs b.name+q) a=lookup (render bs b) q a := by
  have ho : (pre.flatMap (render bs)).length=address bs b.name := by
    rw [rendered_length,hbs,address_at pre b post hfresh]
  rw [table_split bs pre b post hbs,←ho]
  exact lookup_embedded bs _ b _ q a hq

/-- The transported trace has exactly the same ordinary three-symbol TM0 count. -/
theorem actual_executes_table (bs pre : List Block) (b : Block) (post : List Block)
    (hbs : bs=pre++b::post) (hfresh : ∀ a∈pre,a.name≠b.name) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (Turing.TM0.step (machine (bs.flatMap (render bs))))
      (toConfig (shiftConfig (address bs b.name) c)) t
      (toConfig (shiftConfig (address bs b.name) d)) :=
  executes_toTM0 _ (executes_table bs pre b post hbs hfresh hempty h)

/-- Distinct names turn block membership into a sound physical table split. -/
theorem mem_decomposition (bs : List Block) (b : Block) (hb : b∈bs)
    (hnames : (bs.map Block.name).Nodup) :
    ∃ pre post, bs=pre++b::post ∧ ∀ a∈pre,a.name≠b.name := by
  obtain ⟨pre,post,hbs⟩ := List.mem_iff_append.mp hb
  refine ⟨pre,post,hbs,?_⟩
  rw [hbs,List.map_append,List.map_cons] at hnames
  intro a ha
  exact (List.nodup_append.mp hnames).2.2 a.name (List.mem_map.mpr ⟨a,ha,rfl⟩)
    b.name (by simp)

/-- Whole-table trace transport selected by source block membership. -/
theorem executes_mem_table (bs : List Block) (b : Block) (hb : b∈bs)
    (hnames : (bs.map Block.name).Nodup) (hempty : EmptyPorts b)
    {c d : Config} {t : Nat} (h : Executes (step b.body) c t d) :
    Executes (step (bs.flatMap (render bs)))
      (shiftConfig (address bs b.name) c) t (shiftConfig (address bs b.name) d) := by
  obtain ⟨pre,post,hbs,hfresh⟩ := mem_decomposition bs b hb hnames
  exact executes_table bs pre b post hbs hfresh hempty h

/-- Whole-table lookup selected by source block membership. It applies to both
library-call blocks and nonempty patched bridge rows. -/
theorem lookup_mem_table (bs : List Block) (b : Block) (hb : b∈bs)
    (hnames : (bs.map Block.name).Nodup) (q : Nat) (a : Symbol) (hq : q<b.body.length) :
    lookup (bs.flatMap (render bs)) (address bs b.name+q) a=lookup (render bs b) q a := by
  obtain ⟨pre,post,hbs,hfresh⟩ := mem_decomposition bs b hb hnames
  exact lookup_table bs pre b post hbs hfresh q a hq

/-- Every reference into an existing block has a valid global target label. -/
theorem address_local_lt (bs : List Block) (b : Block) (hb : b∈bs)
    (hnames : (bs.map Block.name).Nodup) (q : Nat) (hq : q<b.body.length) :
    address bs b.name+q<(bs.flatMap (render bs)).length := by
  obtain ⟨pre,post,hbs,hfresh⟩ := mem_decomposition bs b hb hnames
  rw [table_split bs pre b post hbs,embedded_length,rendered_length]
  rw [hbs,address_at pre b post hfresh]
  omega

end PNP.BinaryFinitePortAssembly
