import AdS5CFT4.SUSY.SingletonScalarCartan

/-! Physical generator readout in the supertrace-zero matrix
span before passing to the true C=0 projective module.
The dimension combines the two bosonic traces with opposite
coefficients; the SU(4) trace subtraction is exactly 1/4.
Thus these are not the extra bonus B generator. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset

theorem R_read(a b:Fin 4):R a b=
 E (cIdx a) (cIdx b)-(if a=b then (1/4:ℂ) • (∑i:Fin 4,E (cIdx i) (cIdx i)) else 0):=rfl

theorem R_trace_zero:(∑a:Fin 4,R a a)=0:=by
 apply LinearMap.ext
 intro v
 simp only [LinearMap.sum_apply,R,if_pos rfl,LinearMap.sub_apply,LinearMap.smul_apply]
 rw [sum_sub_distrib]
 change (∑a:Fin 4,(fCreate a*fAnnih a) v)-
  ∑a:Fin 4,(1/4:ℂ) • cTotal v=0
 rw [←LinearMap.sum_apply,←cTotal]
 have H:(∑a:Fin 4,(1/4:ℂ))=1:=by norm_num [Fin.sum_univ_four]
 rw [←sum_smul,H,one_smul,sub_self]

theorem D_read:energy=(1/2:ℂ) •
 ((∑i:Fin 2,E (aIdx i) (aIdx i))-(∑i:Fin 2,E (bIdx i) (bIdx i))):=by
 apply LinearMap.ext
 intro v
 unfold energy aTotal bTotal
 simp only [Fin.sum_univ_two,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
   Module.End.one_apply,LinearMap.sum_apply,E_a,E_b_diag,bosNum,LinearMap.neg_apply]
 module

#print axioms R_read
#print axioms R_trace_zero
#print axioms D_read
end AdS5CFT4.SUSY.Singleton
