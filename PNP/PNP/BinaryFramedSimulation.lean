import PNP.BinaryFramedCallSteps
import PNP.FramedCallLayout

/-! Exact finite-zipper simulation inside the paired-cell guarded call layout.
Extending a visited interval consumes one preexisting blank pair; every source
step uses at most five actual compiled transitions. -/
namespace PNP.BinaryFramedSimulation
open PNP.BinaryMachine PNP.ClockedSearch PNP.FramedCallCandidate
open PNP.FramedCallLayout
open PNP.BinaryFramedCallSteps
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 3000000

/-- A physical left move inside the already marked interval leaves both guards
unchanged and preserves the number of marked source cells. -/
theorem left_existing (p : Program) (fr tr : Row) (q next lg rg : Nat)
    (l r L R : List Symbol) (a d old : Symbol) (hq : q<p.length)
    (hl : lookup p q a=some (next,1)) (hn : next<p.length) :
    Executes (step (compile p fr tr)) (embed (q,d::l,a,r) lg rg old L R) 3
      (embed (next,l,d,a::r) lg rg old L R) := by
  simpa only [embed,reversePairs_cons,List.cons_append,pairs_cons,List.append_assoc] using
    move_left p fr tr q next (reversePairs l++exterior lg old L)
      (some false::(pairs r++blanks (2*rg)++R)) a d (some false) hq hl hn (by decide)

/-- Extending left marks one blank pair and consumes one unit of left guard. -/
theorem left_new (p : Program) (fr tr : Row) (q next lg rg : Nat)
    (r L R : List Symbol) (a old : Symbol) (hq : q<p.length)
    (hl : lookup p q a=some (next,1)) (hn : next<p.length) :
    Executes (step (compile p fr tr)) (embed (q,[],a,r) (lg+1) rg old L R) 3
      (embed (next,[],none,a::r) lg rg old L R) := by
  simpa only [embed,reversePairs_nil,List.nil_append,exterior,blanks_two,List.cons_append,
    pairs_cons,List.append_assoc] using
    move_left p fr tr q next (exterior lg old L)
      (some false::(pairs r++blanks (2*rg)++R)) a none none hq hl hn (by decide)

/-- A right move inside the marked interval leaves guards and width unchanged. -/
theorem right_existing (p : Program) (fr tr : Row) (q next lg rg : Nat)
    (l r L R : List Symbol) (a d old : Symbol) (hq : q<p.length)
    (hl : lookup p q a=some (next,2)) (hn : next<p.length) :
    Executes (step (compile p fr tr)) (embed (q,l,a,d::r) lg rg old L R) 5
      (embed (next,a::l,d,r) lg rg old L R) := by
  simpa only [embed,reversePairs_cons,List.cons_append,pairs_cons,List.append_assoc] using
    move_right p fr tr q next (reversePairs l++exterior lg old L)
      (pairs r++blanks (2*rg)++R) a (some false) d (some false) hq hl hn (by decide)

/-- Extending right marks one blank pair and consumes one unit of right guard. -/
theorem right_new (p : Program) (fr tr : Row) (q next lg rg : Nat)
    (l L R : List Symbol) (a old : Symbol) (hq : q<p.length)
    (hl : lookup p q a=some (next,2)) (hn : next<p.length) :
    Executes (step (compile p fr tr)) (embed (q,l,a,[]) lg (rg+1) old L R) 5
      (embed (next,a::l,none,[]) lg rg old L R) := by
  simpa only [embed,reversePairs_cons,List.cons_append,pairs_nil,List.nil_append,blanks_two,
    List.append_assoc] using
    move_right p fr tr q next (reversePairs l++exterior lg old L)
      (blanks (2*rg)++R) a (some false) none none hq hl hn (by decide)

/-- A write keeps the marked interval and its two guards literally unchanged. -/
theorem write_cell (p : Program) (fr tr : Row) (q next lg rg : Nat)
    (l r L R : List Symbol) (a b old : Symbol) (op : Nat) (hq : q<p.length)
    (hl : lookup p q a=some (next,op)) (hn : next<p.length)
    (hop : 3≤op ∧ op≤5) (ha : action op (l,a,r)=some (l,b,r)) :
    Executes (step (compile p fr tr)) (embed (q,l,a,r) lg rg old L R) 1
      (embed (next,l,b,r) lg rg old L R) := by
  have hact : action op (embed (q,l,a,r) lg rg old L R).2=
      some (embed (next,l,b,r) lg rg old L R).2 := by
    have ⟨hoplo,hophi⟩ := hop
    interval_cases op <;> simp_all [action,write,embed]
  exact Executes.next (writes p fr tr q next op _ _ hq hl hn hop hact) (Executes.refl _)

/-- One source step extends at most one endpoint of the contiguous marked
interval and has no access to either exterior frame. -/
theorem one (p : Program) (fr tr : Row) {c d : Config} (lg rg : Nat)
    (old : Symbol) (L R : List Symbol) (hlg : 0<lg) (hrg : 0<rg)
    (hs : step p c=some d) :
    ∃ k lg' rg', k≤5 ∧ lg'≤lg ∧ rg'≤rg ∧ lg≤lg'+1 ∧ rg≤rg'+1 ∧
      width d≤width c+1 ∧ width d+lg'+rg'=width c+lg+rg ∧
      Executes (step (compile p fr tr)) (embed c lg rg old L R) k
        (embed d lg' rg' old L R) := by
  rcases c with ⟨q,l,a,r⟩
  obtain ⟨next,op,t,hl,hn,ha,rfl⟩ := (PNP.BinaryObservation.step_some_iff p _ d).mp hs
  have hq := PNP.BinarySubroutineComposition.lookup_label_lt hl
  have hop : 1≤op ∧ op≤5 := (PNP.BinaryObservation.action_success_iff op (l,a,r)).mp (by simp [ha])
  have ⟨hoplo,hophi⟩ := hop
  interval_cases op
  · simp only [action,↓reduceIte,Option.some.injEq] at ha
    subst t
    cases l with
    | nil =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlg)
      refine ⟨3,j,rg,by omega,by omega,le_rfl,by omega,by omega,?_,?_,?_⟩
      · simp [width,left]
      · simp [width,left]; omega
      · simpa only [left,List.tail_nil,List.head?_nil,Option.getD_none] using
          left_new p fr tr q next j rg r L R a old hq hl hn
    | cons b l =>
      refine ⟨3,lg,rg,by omega,le_rfl,le_rfl,by omega,by omega,?_,?_,?_⟩
      · simp [width,left]; omega
      · simp [width,left]; omega
      · exact left_existing p fr tr q next lg rg l r L R a b old hq hl hn
  · simp only [action,show ¬(2:Nat)=1 by decide,↓reduceIte,Option.some.injEq] at ha
    subst t
    cases r with
    | nil =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrg)
      refine ⟨5,lg,j,le_rfl,le_rfl,by omega,by omega,by omega,?_,?_,?_⟩
      · simp [width,right]
      · simp [width,right]; omega
      · simpa only [right,List.tail_nil,List.head?_nil,Option.getD_none] using
          right_new p fr tr q next lg j l L R a old hq hl hn
    | cons b r =>
      refine ⟨5,lg,rg,le_rfl,le_rfl,le_rfl,by omega,by omega,?_,?_,?_⟩
      · simp [width,right]; omega
      · simp [width,right]; omega
      · exact right_existing p fr tr q next lg rg l r L R a b old hq hl hn
  · simp only [action,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,
      ↓reduceIte,Option.some.injEq] at ha
    subst t
    refine ⟨1,lg,rg,by decide,le_rfl,le_rfl,by omega,by omega,?_,rfl,?_⟩
    · simp [width,write]
    · exact write_cell p fr tr q next lg rg l r L R a none old 3 hq hl hn (by decide) rfl
  · simp only [action,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,
      show ¬(4:Nat)=3 by decide,↓reduceIte,Option.some.injEq] at ha
    subst t
    refine ⟨1,lg,rg,by decide,le_rfl,le_rfl,by omega,by omega,?_,rfl,?_⟩
    · simp [width,write]
    · exact write_cell p fr tr q next lg rg l r L R a (some false) old 4 hq hl hn (by decide) rfl
  · simp only [action,show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=2 by decide,
      show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,↓reduceIte,Option.some.injEq] at ha
    subst t
    refine ⟨1,lg,rg,by decide,le_rfl,le_rfl,by omega,by omega,?_,rfl,?_⟩
    · simp [width,write]
    · exact write_cell p fr tr q next lg rg l r L R a (some true) old 5 hq hl hn (by decide) rfl

/-- A whole source trace has at most fivefold physical overhead. The conserved
width-plus-guards quantity records exact work-region size for later cleanup. -/
theorem simulates (p : Program) (fr tr : Row) {c d : Config} {t : Nat}
    (he : Executes (step p) c t d) (lg rg : Nat) (old : Symbol) (L R : List Symbol)
    (hlg : t≤lg) (hrg : t<rg) :
    ∃ k lg' rg', k≤5*t ∧ lg'≤lg ∧ rg'≤rg ∧ lg≤t+lg' ∧ rg≤t+rg' ∧
      width d≤width c+t ∧ width d+lg'+rg'=width c+lg+rg ∧
      Executes (step (compile p fr tr)) (embed c lg rg old L R) k
        (embed d lg' rg' old L R) := by
  induction he generalizing lg rg with
  | refl c =>
    exact ⟨0,lg,rg,le_rfl,le_rfl,le_rfl,by omega,by omega,by omega,rfl,Executes.refl _⟩
  | @next c mid d t hs ht ih =>
    obtain ⟨k₁,lg₁,rg₁,hk₁,hl₁,hr₁,hgl₁,hgr₁,hw₁,hsize₁,h₁⟩ :=
      one p fr tr lg rg old L R (by omega) (by omega) hs
    obtain ⟨k₂,lg₂,rg₂,hk₂,hl₂,hr₂,hgl₂,hgr₂,hw₂,hsize₂,h₂⟩ :=
      ih lg₁ rg₁ (by omega) (by omega)
    refine ⟨k₁+k₂,lg₂,rg₂,by omega,hl₂.trans hl₁,hr₂.trans hr₁,
      by omega,by omega,by omega,hsize₂.trans hsize₁,executes_trans h₁ h₂⟩

end PNP.BinaryFramedSimulation
