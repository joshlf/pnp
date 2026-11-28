import PNP.BinaryExternalMalformedPaths
import PNP.ExternalParserCases
import PNP.ExternalParserBounds

/-! All malformed ordinary inputs physically halt with false within the stated
quadratic initialization budget. The case split is exhaustive for the real codec. -/
namespace PNP.BinaryExternalMalformed
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalRejection PNP.BinaryExternalMalformedPaths
open PNP.OracleCircuit (unary)

 theorem bounded_of (y : Word) (t : Nat) (h : Rejected (initial y) t)
    (ht : t≤256*(y.length+1)^2) :
    ∃ t c, t≤256*(y.length+1)^2 ∧ Executes (step program) (initial y) t c ∧
      c.1=addr "rejectHalt" ∧ c.2.2.1=some false ∧ step program c=none := by
  obtain ⟨c,hc,hq,hh,hs⟩ := h
  exact ⟨t,c,ht,hc,hq,hh,hs⟩

 theorem malformed (y : Word) (hy : PNP.BoundedAcceptance.parse y=none) :
    ∃ t c, t≤256*(y.length+1)^2 ∧ Executes (step program) (initial y) t c ∧
      c.1=addr "rejectHalt" ∧ c.2.2.1=some false ∧ step program c=none := by
  rcases PNP.ExternalParserCases.malformed_cases y hy with rfl | ⟨w,rfl⟩ | ⟨e,rfl⟩ | ⟨e,n,rfl⟩ |
    ⟨e,n,w,rfl,hbad⟩
  · exact bounded_of [] 2 empty (by norm_num)
  · apply bounded_of _ _ (prefix_one w)
    simp only [List.length_cons]
    nlinarith [Nat.zero_le (w.length*w.length)]
  · apply bounded_of _ _ (missing_e e)
    simp only [List.length_cons,List.length_replicate]
    nlinarith [Nat.zero_le (e*e)]
  · apply bounded_of _ _ (missing_n e n)
    simp only [List.length_cons,List.length_append,unary,List.length_replicate,List.length_nil]
    nlinarith [Nat.zero_le (e*e),Nat.zero_le (n*n),Nat.zero_le (e*n)]
  · rcases hbad with hn | ⟨x,s,rfl,hx⟩ | ⟨x,s,b,rest,rfl,hx⟩
    · apply bounded_of _ _ (underlength e n w hn)
      simpa [word,unary,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        PNP.ExternalParserBounds.underlength e n w.length
    · subst n
      apply bounded_of _ _ (unterminated e x s)
      simpa [word,unary,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        PNP.ExternalParserBounds.suffix_unterminated e x.length (x++List.replicate s true).length
    · subst n
      apply bounded_of _ _ (trailing e x s b rest)
      have hs : s≤(x++unary s++b::rest).length := by simp [unary]; omega
      simpa [word,unary,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        PNP.ExternalParserBounds.suffix_trailing e x.length (x++unary s++b::rest).length s hs

end PNP.BinaryExternalMalformed
