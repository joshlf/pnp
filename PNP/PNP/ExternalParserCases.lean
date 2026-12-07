import PNP.BoundedAcceptance

/-!
Exhaustive raw-word case decompositions supporting the external initializer's
malformed-input rejection proof.
-/
namespace PNP.ExternalParserCases
open PNP.BinaryMachine
open PNP.OracleCircuit (unary parseUnary parseUnary_sound)

/-- Unary parsing fails iff `w` consists solely of `true` bits (no `false`
terminator). -/
theorem unary_none (w : Word) : parseUnary w=none ↔ w=List.replicate w.length true := by
  induction w with
  | nil => simp [parseUnary]
  | cons b w ih => cases b <;> simp [parseUnary,List.replicate_succ,ih]

/-- Every binary word `w` either consists entirely of `true` bits or begins
with a complete `false`-terminated unary field `unary n` followed by `rest`. -/
theorem unary_cases (w : Word) :
    w=List.replicate w.length true ∨ ∃ n rest, w=unary n++rest := by
  cases hp : parseUnary w with
  | none => exact Or.inl ((unary_none w).mp hp)
  | some p => exact Or.inr ⟨p.1,p.2,parseUnary_sound w p.1 p.2 hp⟩

/-- After the leading `false` and two valid unary headers `unary e` and
`unary n`, `BoundedAcceptance.parse` reduces directly to `parseBody n w`. -/
theorem parse_fields (e n : Nat) (w : Word) :
    PNP.BoundedAcceptance.parse (false::(unary e++unary n++w))=
      (PNP.BoundedAcceptance.parseBody n w).map (fun p => (e,p.1,p.2)) := by
  simp [PNP.BoundedAcceptance.parse,PNP.BoundedAcceptance.parseTail,List.append_assoc]
  cases PNP.BoundedAcceptance.parseBody n w <;> rfl

/-- Exhaustive structural split of any raw input word `y`: empty, wrong leading
bit `true`, missing terminator in the first unary header, missing terminator in
the second unary header, or two complete unary headers followed by a residual
body `w`. -/
theorem input_cases (y : Word) :
    y=[] ∨ (∃ w,y=true::w) ∨
    (∃ k,y=false::List.replicate k true) ∨
    (∃ e k,y=false::(unary e++List.replicate k true)) ∨
    (∃ e n w,y=false::(unary e++unary n++w)) := by
  cases y with
  | nil => exact Or.inl rfl
  | cons b y =>
    cases b with
    | true => exact Or.inr (Or.inl ⟨y,rfl⟩)
    | false =>
      rcases unary_cases y with h | ⟨e,tail,h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨y.length,congrArg (false::·) h⟩))
      · rcases unary_cases tail with ht | ⟨n,w,ht⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e,tail.length,by rw [h,ht]; simp only [List.length_replicate]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e,n,w,by rw [h,ht]; simp [List.append_assoc]⟩)))

/-- Refines `input_cases` under `parse y = none`: when both unary headers are
present, the residual body `w` fails because it is shorter than `n`, has an
unterminated unary suffix after its `n`-bit prefix `x`, or has nonempty trailing
data after that suffix. -/
theorem malformed_cases (y : Word) (hy : PNP.BoundedAcceptance.parse y=none) :
    y=[] ∨ (∃ w,y=true::w) ∨
    (∃ k,y=false::List.replicate k true) ∨
    (∃ e k,y=false::(unary e++List.replicate k true)) ∨
    (∃ e n w,y=false::(unary e++unary n++w) ∧
      (w.length<n ∨
       (∃ x s,w=x++List.replicate s true ∧ x.length=n) ∨
       (∃ x s b rest,w=x++unary s++b::rest ∧ x.length=n))) := by
  rcases input_cases y with hz | hp | he | hn | ⟨e,n,w,hw⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hn)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e,n,w,hw,?_⟩)))
    by_cases hn : w.length<n
    · exact Or.inl hn
    · have hlen : n≤w.length := by omega
      have hx : (w.take n).length=n := by simp [List.length_take,Nat.min_eq_left hlen]
      cases hu : parseUnary (w.drop n) with
      | none =>
        right; left
        refine ⟨w.take n,(w.drop n).length,?_,hx⟩
        calc w=w.take n++w.drop n := (List.take_append_drop n w).symm
             _=w.take n++List.replicate (w.drop n).length true := congrArg (w.take n ++ ·) ((unary_none _).mp hu)
      | some p =>
        obtain ⟨s,rest⟩ := p
        cases rest with
        | nil =>
          rw [hw,parse_fields] at hy
          simp [PNP.BoundedAcceptance.parseBody,hu,hlen] at hy
        | cons b rest =>
          right; right
          refine ⟨w.take n,s,b,rest,?_,hx⟩
          calc w=w.take n++w.drop n := (List.take_append_drop n w).symm
               _=w.take n++unary s++b::rest := by
                 rw [parseUnary_sound _ s (b::rest) hu,List.append_assoc]

end PNP.ExternalParserCases
