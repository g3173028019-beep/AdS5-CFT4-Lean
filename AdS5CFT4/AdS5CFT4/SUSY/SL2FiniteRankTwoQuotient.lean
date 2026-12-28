import AdS5CFT4.SUSY.SL2FiniteRankTwo
/-! Exact rank-two quotient of the four primary span. Two
actual matrix probe values separate P3 and P4; the kernel is
therefore precisely the pair of Cayley-Hamilton relations.
No generally stated low-rank counting assumption. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
theorem rank_two_independent(a b:ℂ)(h:a • P3 2+b • P4 2=0):a=0∧b=0:=by
 have E(i:Fin 2):a*(if i=0 then 4 else -4)+b*(if i=0 then 0 else 4)=0:=by
  have J:=congrArg (evMap (probe2 i)) h
  have M(c:ℂ)(p:R2):evMap (probe2 i) (c • p)=c*evMap (probe2 i) p:=MvPolynomial.smul_eval _ _ _
  simpa only [map_add,M,probe2_P3,probe2_P4,map_zero] using J
 have A:=E 0
 have B:=E 1
 norm_num at A B
 constructor
 · exact A
 · rw [A] at B;norm_num at B;exact B
theorem rank_two_read(v:Fin 4→ℂ):
 spanRead 2 v=(v 0/2+v 2) • P3 2+(v 1+v 3) • P4 2:=by
 simp only [spanRead,states,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_succ]
 norm_num [states,rank_two_relations.1,rank_two_relations.2,smul_smul,add_smul]
 module
theorem rank_two_kernel(v:Fin 4→ℂ):
 spanRead 2 v=0 ↔ v 0/2+v 2=0∧v 1+v 3=0:=by
 rw [rank_two_read]
 constructor
 · exact rank_two_independent _ _
 · rintro ⟨A,B⟩;rw [A,B,zero_smul,zero_smul,zero_add]
#print axioms rank_two_independent
#print axioms rank_two_kernel
end AdS5CFT4.SUSY.SL2Finite
