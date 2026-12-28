import AdS5CFT4.SUSY.BoundaryFreeFermionJets
/-! Exact axial values of the boundary fermion derivatives.
The real prefactor 4c4 is fixed by the image kernel, not by a
fit to displacement C_D. Matrix weights come from actual
tangential derivatives computed above. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin
def fScale(r:ℝ)(n:ℕ):ℂ:=(4*c4/r^n:ℝ)
lemma axis_grad_read(r:ℝ)(h:r≠0)(i:Fin 3):
 -gGrad (axis r) i=(4*c4/r^3)*(if i=0 then 1 else 0):=by
 fin_cases i <;>simp [gGrad,norm3,axis,Fin.sum_univ_three] <;>field_simp [h] <;>ring
lemma axis_hess_read(r:ℝ)(h:r≠0)(i j:Fin 3):
 -gHess (axis r) i j=(4*c4/r^4)*slope j*(if i=j then 1 else 0):=by
 fin_cases i <;>fin_cases j <;>simp [gHess,norm3,axis,slope,Fin.sum_univ_three] <;>field_simp [h] <;>ring
def hessCoeff(i j k:Fin 3):ℝ:=
 (-4)*((if j=k∧i=0 then 1 else 0)+(if i=k∧j=0 then 1 else 0)+(if i=j∧k=0 then 1 else 0))+
 24*(if i=0∧j=0∧k=0 then 1 else 0)
lemma axis_third_read(r:ℝ)(h:r≠0)(i j k:Fin 3):
 -gThird (axis r) i j k=(4*c4/r^5)*hessCoeff i j k:=by
 fin_cases i <;>fin_cases j <;>fin_cases k <;>
  simp [gThird,norm3,axis,hessCoeff,Fin.sum_univ_three] <;>field_simp [h] <;>ring
lemma hessCoeff_read(j k:Fin 3):
 (∑i:Fin 3,(hessCoeff i j k:ℂ) • gamma3 i)=hessMatrix j k:=by
 fin_cases j <;>fin_cases k <;>simp [hessCoeff,hessMatrix,Fin.sum_univ_three] <;>module
theorem actual_fB_axis(r:ℝ)(h:r≠0):
 fB (axis r)=fScale r 3 • (fermP 1*gamma3 0):=by
 simp only [fB,axis_grad_read r h,mul_ite,mul_one,mul_zero,ite_smul,zero_smul,
  Finset.sum_ite_eq',Finset.mem_univ,if_true]
 rfl
theorem actual_fBD_axis(r:ℝ)(h:r≠0)(j:Fin 3):
 fBD (axis r) j=(fScale r 4*(slope j:ℂ)) • (fermP 1*gamma3 j):=by
 simp only [fBD,axis_hess_read r h,mul_ite,mul_one,mul_zero,ite_smul,zero_smul,
  Finset.sum_ite_eq',Finset.mem_univ,if_true]
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 congr 1
 change ((4*c4/r^4*slope j:ℝ):ℂ)=_
 exact Complex.ofReal_mul _ _
theorem actual_fBDD_axis(r:ℝ)(h:r≠0)(j k:Fin 3):
 fBDD (axis r) j k=fScale r 5 • (fermP 1*hessMatrix j k):=by
 simp only [fBDD,axis_third_read r h,RCLike.real_smul_eq_coe_smul (K:=ℂ),Complex.ofReal_mul]
 rw [←hessCoeff_read,Matrix.mul_sum,Finset.smul_sum]
 simp only [mul_smul_comm,smul_smul,fScale]
 apply Finset.sum_congr rfl;intro i _
 congr 1
 change ((4*c4/r^5*hessCoeff i j k:ℝ):ℂ)=_
 exact Complex.ofReal_mul _ _
#print axioms actual_fB_axis
#print axioms actual_fBD_axis
#print axioms actual_fBDD_axis
end AdS5CFT4.SUSY.BoundaryFree
