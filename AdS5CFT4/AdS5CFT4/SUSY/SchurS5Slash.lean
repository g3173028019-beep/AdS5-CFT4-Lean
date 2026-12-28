import AdS5CFT4.SUSY.SchurS5Gamma
/-! Actual finite ambient Clifford symbol and tangent projection. A
redundant projected coordinate frame is global, no nonexistent global
coordinate five-frame is presumed. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SphereSpin
abbrev Vec:=Fin 6→ℂ
def inner(u v:Vec):ℂ:=∑i,u i*v i
def slash(u:Vec):Mat6:=∑i,u i • γ i
lemma slash_add(u v:Vec):slash (u+v)=slash u+slash v:=by
 simp [slash,add_smul,Finset.sum_add_distrib]
lemma slash_sub(u v:Vec):slash (u-v)=slash u-slash v:=by
 simp [slash,sub_smul,Finset.sum_sub_distrib]
lemma slash_smul (c:ℂ) (u:Vec):slash (c • u)=c • slash u:=by
 simp [slash,Finset.smul_sum,smul_smul]
lemma slash_mul (u v:Vec):
 slash u*slash v=∑i,∑j,(u i*v j) • (γ i*γ j):=by
 simp [slash,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
 simp [mul_comm]
theorem cliff_symbol(u v:Vec):slash u*slash v+slash v*slash u=(2*inner u v) • (1:Mat6):=by
 rw [slash_mul,slash_mul]
 have E:(∑i,∑j,(v i*u j) • (γ i*γ j)) =
        ∑i,∑j,(u i*v j) • (γ j*γ i):=by
   rw [Finset.sum_comm]
   simp [mul_comm]
 rw [E,←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib,←smul_add,cliff]
 simp only [smul_ite,smul_zero,smul_smul]
 simp [Finset.sum_ite_eq,Finset.mem_univ]
 rw [←Finset.sum_smul]
 congr 1
 simp [inner,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
theorem square_symbol(u:Vec):slash u*slash u=inner u u • (1:Mat6):=by
 have H:=cliff_symbol u u
 ext a b
 have E:=congrArg (fun M:Mat6=>M a b) H
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at E ⊢
 linear_combination E/2
def axis (i:Fin 6):Vec:=fun j=>if j=i then 1 else 0
lemma slash_axis(i:Fin 6):slash (axis i)=γ i:=by
 classical
 simp [slash,axis,ite_smul]
def tangent(x:Vec)(i:Fin 6):Vec:=axis i-x i • x
lemma inner_axis_left(x:Vec)(i:Fin 6):inner (axis i) x=x i:=by
 simp [inner,axis,ite_mul]
lemma inner_axis_right(x:Vec)(i:Fin 6):inner x (axis i)=x i:=by
 simp [inner,axis,mul_ite]
lemma tangent_symbol(x:Vec)(i:Fin 6):
 slash (tangent x i)=γ i-x i • slash x:=by
 rw [tangent,slash_sub,slash_axis,slash_smul]
lemma tangent_orthogonal(x:Vec)(i:Fin 6)(h:inner x x=1):
 inner (tangent x i) x=0:=by
 simp [inner,tangent,sub_mul,mul_assoc,←Finset.mul_sum,Finset.sum_sub_distrib,inner,axis,ite_mul,show (∑j,x j*x j)=1 from h]
theorem tangent_norm(x:Vec)(i:Fin 6)(h:inner x x=1):
 inner (tangent x i) (tangent x i)=1-(x i)^2:=by
 simp only [inner,tangent,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_sub,
   Finset.sum_sub_distrib]
 simp_rw [show ∀j,axis i j*axis i j=if j=i then (1:ℂ) else 0 from by intro j;by_cases H:j=i<;>simp [axis,H]]
 simp [axis,ite_mul,mul_ite,←mul_assoc]
 ring_nf
 rw [←Finset.mul_sum]
 have H : (∑j,(x j)^2)=1:=by simpa [inner,pow_two] using h
 rw [H]
 ring
theorem tangent_trace(x:Vec)(h:inner x x=1):
 ∑i,inner (tangent x i) (tangent x i)=5:=by
 simp_rw [tangent_norm x _ h,pow_two]
 rw [Finset.sum_sub_distrib]
 change (∑_ : Fin 6,(1:ℂ))-inner x x=5
 rw [h]
 norm_num
#print axioms cliff_symbol
#print axioms tangent_orthogonal
#print axioms tangent_trace
end AdS5CFT4.SUSY.SphereSpin
