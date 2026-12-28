import AdS5CFT4.Protected.FiniteColorCenterDistinctSpan
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open scoped Classical BigOperators
variable {F G:Type*}[Fintype F][Fintype G]{N n:ℕ}
def literalFlavorRename(N:ℕ)(g:F→G):PolyF F N→ₐ[ℂ]PolyF G N:=rename (fun e=>(g e.1,e.2))
lemma actual_literal_trace_rename(N:ℕ)(g:F→G)(f:Fin n→F)(s:P n):
 literalFlavorRename N g (traceLiteral (N:=N) f s)=traceLiteral (N:=N) (g∘f) s:=by
 unfold traceLiteral wordLiteral literalFlavorRename
 simp only [map_sum,map_prod,rename_X,entry,Function.comp_apply]
lemma actual_literal_packet_rename(N:ℕ)(g:F→G)(f:Fin n→F)(v:P n→ℂ):
 literalFlavorRename N g (literalPacket N f v)=literalPacket N (g∘f) v:=by
 unfold literalPacket;rw [map_sum];apply sum_congr rfl;intro s _
 rw [map_mul,actual_literal_trace_rename]
 simp [literalFlavorRename]
theorem actual_literal_center_rename(N:ℕ)(g:F→G):
 (literalFlavorRename N g).comp (literalCenterSet N (univ:Finset F))=(literalCenterSet N (univ:Finset G)).comp (literalFlavorRename N g):=by
 apply MvPolynomial.algHom_ext
 rintro ⟨a,i,j⟩
 simp only [AlgHom.comp_apply,literalCenterSet,aeval_X,mem_univ,true_and,literalFlavorRename,rename_X]
 by_cases h:i=j <;> simp [h,centerDiagonal,map_sum]
theorem actual_repeated_center_packet(hN:0<N)(f:Fin n→F)(v:P n→ℂ):
 ∃w:P n→ℂ,literalCenterSet N (univ:Finset F) (literalPacket N f v)=literalPacket N f w:=by
 let z:=literalPacket N (id:Fin n→Fin n) v
 have Z:z∈literalTraceSpan N (id:Fin n→Fin n):=⟨v,rfl⟩
 obtain ⟨w,W⟩:=actual_center_distinct_span hN univ z Z
 change literalPacket N (id:Fin n→Fin n) w=literalCenterSet N univ z at W
 have J (c:P n→ℂ):literalFlavorRename N f (literalPacket N (id:Fin n→Fin n) c)=literalPacket N f c:=by
   simpa [Function.comp_def] using actual_literal_packet_rename N f (id:Fin n→Fin n) c
 have R:=congrArg (fun Q:PolyF (Fin n) N→ₐ[ℂ]PolyF F N=>Q z) (actual_literal_center_rename N f)
 change literalFlavorRename N f (literalCenterSet N univ z)=literalCenterSet N univ (literalFlavorRename N f z) at R
 refine ⟨w,?_⟩
 calc _=literalCenterSet N univ (literalFlavorRename N f z):=by unfold z;rw [J]
      _=literalFlavorRename N f (literalCenterSet N univ z):=R.symm
      _=literalFlavorRename N f (literalPacket N (id:Fin n→Fin n) w):=congrArg (literalFlavorRename N f) W.symm
      _=literalPacket N f w:=J w
#print axioms actual_literal_center_rename
#print axioms actual_repeated_center_packet
end AdS5CFT4.Protected.MultiFlavorJM
