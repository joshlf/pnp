import PNP.BinaryUnaryRecord

/-! Counted read-only bridge scans used by the supplied dispatcher. Each theorem
requires the actual instruction lookup equations of the resolved finite table;
all delimiter transfers, including a final write or symbol-cell move, are counted. -/
namespace PNP.BinaryDispatchBridges
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinaryUnaryRecord
open PNP.BinaryCounter (executes_trans)

private theorem step_instruction (p : Program) (q next op : Nat) (t t' : TapeData)
    (hl : lookup p q t.2.1=some (next,op)) (hn : next<p.length)
    (ha : action op t=some t') : step p (q,t)=some (next,t') := by
  simp only [step,hl,Option.bind_some,hn,↓reduceIte,ha,Option.map_some]

/-- Enter a rightward scan and stop on its ending delimiter. -/
theorem enter_right (p : Program) (entry scan n : Nat) (l r : List Symbol)
    (he : lookup p entry none=some (scan,2))
    (hs : lookup p scan (some true)=some (scan,2)) (hq : scan<p.length) :
    Executes (step p) (entry,l,none,List.replicate n (some true)++none::r) (n+1)
      (scan,List.replicate n (some true)++none::l,none,r) := by
  have hm : step p (entry,l,none,List.replicate n (some true)++none::r)=
      some (cursor scan (none::l) (List.replicate n (some true)++none::r)) := by
    apply step_instruction p entry scan 2 _ _ he hq
    cases n <;> rfl
  have ht := right_replicate p scan (some true) n (none::l) (none::r) hq hs
  exact Executes.next hm ht

/-- Enter a leftward scan and stop on its ending delimiter. -/
theorem enter_left (p : Program) (entry scan n : Nat) (l r : List Symbol)
    (he : lookup p entry none=some (scan,1))
    (hs : lookup p scan (some true)=some (scan,1)) (hq : scan<p.length) :
    Executes (step p) (entry,List.replicate n (some true)++none::l,none,r) (n+1)
      (scan,l,none,List.replicate n (some true)++none::r) := by
  have hm : step p (entry,List.replicate n (some true)++none::l,none,r)=
      some (leftAt scan l (List.replicate n true) (none::r)) := by
    cases n <;> simp only [List.replicate_succ,List.cons_append,leftAt,List.map_replicate]
    all_goals
      apply step_instruction p entry scan 1 _ _ he hq
      rfl
  have ht := left_scan p scan (List.replicate n true) l (none::r) hq (by
    intro b hb
    have hb' : b=true := (List.mem_replicate.mp hb).2
    subst b
    exact hs)
  simpa only [List.length_replicate,List.reverse_replicate,List.map_replicate] using Executes.next hm ht

/-- One rightward unary field crossing, including the final blank-write jump. -/
theorem cross_right (p : Program) (entry scan target n : Nat) (l r : List Symbol)
    (he : lookup p entry none=some (scan,2))
    (hs : lookup p scan (some true)=some (scan,2))
    (hf : lookup p scan none=some (target,3)) (hq : scan<p.length) (ht : target<p.length) :
    Executes (step p) (entry,l,none,List.replicate n (some true)++none::r) (n+2)
      (target,List.replicate n (some true)++none::l,none,r) := by
  have h := enter_right p entry scan n l r he hs hq
  have hm : step p (scan,List.replicate n (some true)++none::l,none,r)=
      some (target,List.replicate n (some true)++none::l,none,r) :=
    step_instruction p scan target 3 _ _ hf ht rfl
  simpa [Nat.add_assoc] using executes_trans h (Executes.next hm (Executes.refl _))

/-- One leftward unary field crossing, including the final blank-write jump. -/
theorem cross_left (p : Program) (entry scan target n : Nat) (l r : List Symbol)
    (he : lookup p entry none=some (scan,1))
    (hs : lookup p scan (some true)=some (scan,1))
    (hf : lookup p scan none=some (target,3)) (hq : scan<p.length) (ht : target<p.length) :
    Executes (step p) (entry,List.replicate n (some true)++none::l,none,r) (n+2)
      (target,l,none,List.replicate n (some true)++none::r) := by
  have h := enter_left p entry scan n l r he hs hq
  have hm : step p (scan,l,none,List.replicate n (some true)++none::r)=
      some (target,l,none,List.replicate n (some true)++none::r) :=
    step_instruction p scan target 3 _ _ hf ht rfl
  simpa [Nat.add_assoc] using executes_trans h (Executes.next hm (Executes.refl _))

/-- Two rightward fields, charging both delimiter crossings and the exit write. -/
theorem cross_two_right (p : Program) (entry first second target n m : Nat) (l r : List Symbol)
    (he : lookup p entry none=some (first,2))
    (hfirst : lookup p first (some true)=some (first,2))
    (hcross : lookup p first none=some (second,2))
    (hsecond : lookup p second (some true)=some (second,2))
    (hf : lookup p second none=some (target,3))
    (hq : first<p.length) (hs : second<p.length) (ht : target<p.length) :
    Executes (step p)
      (entry,l,none,List.replicate n (some true)++none::(List.replicate m (some true)++none::r))
      (n+m+3)
      (target,List.replicate m (some true)++none::(List.replicate n (some true)++none::l),none,r) := by
  have h₁ := enter_right p entry first n l (List.replicate m (some true)++none::r) he hfirst hq
  have h₂ := cross_right p first second target m (List.replicate n (some true)++none::l) r
    hcross hsecond hf hs ht
  have h := executes_trans h₁ h₂
  convert h using 1
  omega

/-- Two leftward fields; n is the first width encountered while moving left. -/
theorem cross_two_left (p : Program) (entry first second target n m : Nat) (l r : List Symbol)
    (he : lookup p entry none=some (first,1))
    (hfirst : lookup p first (some true)=some (first,1))
    (hcross : lookup p first none=some (second,1))
    (hsecond : lookup p second (some true)=some (second,1))
    (hf : lookup p second none=some (target,3))
    (hq : first<p.length) (hs : second<p.length) (ht : target<p.length) :
    Executes (step p)
      (entry,List.replicate n (some true)++none::(List.replicate m (some true)++none::l),none,r)
      (n+m+3)
      (target,l,none,List.replicate m (some true)++none::(List.replicate n (some true)++none::r)) := by
  have h₁ := enter_left p entry first n (List.replicate m (some true)++none::l) r he hfirst hq
  have h₂ := cross_left p first second target m l (List.replicate n (some true)++none::r)
    hcross hsecond hf hs ht
  have h := executes_trans h₁ h₂
  convert h using 1
  omega

/-- Cross the saved program leftwards and move onto the actual supplied symbol
cell; the symbol and both exterior frames are unchanged. -/
theorem to_symbol (p : Program) (entry scan target e : Nat) (s : Symbol) (l r : List Symbol)
    (he : lookup p entry none=some (scan,1))
    (hs : lookup p scan (some true)=some (scan,1))
    (hf : lookup p scan none=some (target,1)) (hq : scan<p.length) (ht : target<p.length) :
    Executes (step p) (entry,List.replicate e (some true)++none::s::l,none,r) (e+2)
      (target,l,s,none::(List.replicate e (some true)++none::r)) := by
  have h := enter_left p entry scan e (s::l) r he hs hq
  have hm : step p (scan,s::l,none,List.replicate e (some true)++none::r)=
      some (target,l,s,none::(List.replicate e (some true)++none::r)) :=
    step_instruction p scan target 1 _ _ hf ht rfl
  simpa [Nat.add_assoc] using executes_trans h (Executes.next hm (Executes.refl _))

end PNP.BinaryDispatchBridges
