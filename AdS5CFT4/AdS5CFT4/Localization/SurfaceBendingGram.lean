import AdS5CFT4.Localization.SurfaceBendingTangent
/-! Actual four-dimensional D3 induced matrix in the scaled frame and
full determinant reduction. The 2×2 calculation is exact by Sylvester,
not a hand-assigned quadratic form. -/
noncomputable section
open Real Matrix Finset
namespace AdS5CFT4.Localization.SurfaceBending
theorem base_frame(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0)(i j:Fin 4):
    ((rawGrad κ ε v P i 0)*(rawGrad κ ε v P j 0)+
     (rawGrad κ ε v P i 1)*(rawGrad κ ε v P j 1)+
     (rawGrad κ ε v P i 4)*(rawGrad κ ε v P j 4))/(v 2)^2+
     (rawGrad κ ε v P i 5)*(rawGrad κ ε v P j 5)+
     (rawGrad κ ε v P i 6)*(rawGrad κ ε v P j 6) = if i=j then 1 else 0:=by
  fin_cases i <;> fin_cases j <;>
    simp [rawGrad,vel,frame,scale,Z] <;>
    try field_simp [Z] <;> try ring <;> try nlinarith [sin_sq_add_cos_sq (v 3)]
theorem gram_entry(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ)(i j:Fin 4):
    gram κ ε p i j=(if i=j then 1 else 0)+
      (jac κ ε p 0 i*jac κ ε p 0 j+jac κ ε p 1 i*jac κ ε p 1 j):=by
  simp [gram,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
theorem physical_gram(κ ε:ℝ)(v:Fin 4→ℝ)(P:Matrix (Fin 2) (Fin 4) ℝ)(Z:v 2≠0)(i j:Fin 4):
    SurfaceProbe.metric (v 2) (rawGrad κ ε v P i) (rawGrad κ ε v P j)=
      gram κ ε (fluct (v 2) (v 3) P) i j:=by
  let U:=fun (i:Fin 4) (b:Fin 2)↦rawGrad κ ε v P i (if b=0 then 2 else 3)/(v 2)
  have E:rotate (v 3) (U i) 0*rotate (v 3) (U j) 0+
      rotate (v 3) (U i) 1*rotate (v 3) (U j) 1=U i 0*U j 0+U i 1*U j 1:=rotate_dot _ _ _
  dsimp [U] at E
  rw [rotate_jac κ ε v P Z i 0,rotate_jac κ ε v P Z j 0,
      rotate_jac κ ε v P Z i 1,rotate_jac κ ε v P Z j 1] at E
  have B:=base_frame κ ε v P Z i j
  rw [gram_entry,E]
  unfold SurfaceProbe.metric
  norm_num at E ⊢
  rw [←B]
  field_simp [Z] <;>ring
theorem det_reduce(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    (gram κ ε p).det=(1+jac κ ε p*(jac κ ε p)ᵀ).det:=
  Matrix.det_one_add_mul_comm _ _
def c(κ:ℝ):ℝ:=1+κ^2
def radial(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=
  (gram κ ε p).det
def dotcol(p:Matrix (Fin 2) (Fin 4) ℝ)(i:Fin 4):ℝ:=p 0 i^2+p 1 i^2
def normgrad(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=∑i,dotcol p i
def q00(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=∑i,p 0 i^2
def q11(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=∑i,p 1 i^2
def q01(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=∑i,p 0 i*p 1 i
def a(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=2*κ*p 0 2
def d(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=2*κ*p 1 3
def b(κ:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):ℝ:=κ*(p 1 2+p 0 3)
theorem det_exact(κ ε:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ):
    radial κ ε p=(c κ+ε*a κ p+ε^2*q00 p)*(c κ+ε*d κ p+ε^2*q11 p)-
      (ε*b κ p+ε^2*q01 p)^2:=by
  unfold radial
  rw [det_reduce,Matrix.det_fin_two]
  norm_num [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply,add_apply,one_apply,jac,c,a,d,b,q00,q11,q01]
  ring
theorem normgrad_eq(p:Matrix (Fin 2) (Fin 4) ℝ):normgrad p=q00 p+q11 p:=by
  unfold normgrad dotcol q00 q11
  rw [sum_add_distrib]
#print axioms physical_gram
#print axioms det_exact
end AdS5CFT4.Localization.SurfaceBending
