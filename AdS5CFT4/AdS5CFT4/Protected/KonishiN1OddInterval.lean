import AdS5CFT4.Protected.AnalyticSpinTwoExpansion
import Mathlib.Tactic.LinearCombination

/-! Selected N=1 mixed chiral interval in a real scalar long
superfield two-point. Four independent actual exterior coordinates
θ0,θ1,barθ0,barθ1; Euclidean σ=(1,iσ_1,iσ_2,iσ_3).
The scalar factor in the long-superprimary Ward two-point is an
independent SCFT input. We derive the nilpotent interval and
contraction algebra from literal exterior multiplication. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiN1
open AdS5CFT4.Protected.Analytic Matrix Finset Complex
open scoped BigOperators Matrix

def sigma:Fin 4→M:=![!![1,0;0,1],!![0,I;I,0],!![0,1;-1,0],!![I,0;0,-I]]
theorem sigma_mixed(i j:Fin 4):mixedDet (sigma i) (sigma j)=if i=j then 2 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [sigma,mixedDet,Complex.I_mul_I]
def slash(x:Fin 4→ℂ):M:=!![x 0+I*x 3,I*x 1+x 2;I*x 1-x 2,x 0-I*x 3]
def q(x:Fin 4→ℂ):ℂ:=∑i:Fin 4,(x i)^2
theorem slash_det(x:Fin 4→ℂ):(slash x).det=q x:=by
  rw [Matrix.det_fin_two]
  unfold slash q
  norm_num [Fin.sum_univ_four]
  linear_combination -((x 1)^2+(x 3)^2)*Complex.I_mul_I
lemma sigma_sum(x:Fin 4→ℂ):∑i:Fin 4,x i • W (sigma i)=W (slash x):=by
  unfold W slash sigma
  simp [Fin.sum_univ_four,smul_add,smul_smul,add_smul,sub_smul]
  module
theorem Wsigma_pair(i j:Fin 4):W (sigma i)*W (sigma j)=(if i=j then (-2:ℂ) else 0) • top:=by
  rw [products,sigma_mixed];split_ifs <;>simp
lemma top_from_square:top=(-1/2:ℂ) • (W (sigma 0)*W (sigma 0)):=by
  rw [Wsigma_pair,if_pos rfl,smul_smul];norm_num
lemma top_W(B:M):top*W B=0:=by
  rw [top_from_square,smul_mul_assoc,mul_assoc,products,mul_smul_comm,Wtop,smul_zero,smul_zero]
lemma top_sq:top*top=0:=by
  calc top*top=top*((-1/2:ℂ) • (W (sigma 0)*W (sigma 0))):=congrArg (fun h:G=>top*h) top_from_square
       _=0:=by rw [mul_smul_comm,←mul_assoc,top_W,zero_mul,smul_zero]
lemma slash_square(x:Fin 4→ℂ):W (slash x)*W (slash x)=(-2*q x) • top:=by rw [square,slash_det]
/-- Actual nilpotent coordinate displacement squared in the
Euclidean mixed interval current source. -/
def interval(x:Fin 4→ℂ):G:=∑i:Fin 4,(A (x i)+(2*I:ℂ) • W (sigma i))^2
theorem interval_read(x:Fin 4→ℂ):
    interval x=A (q x)+(4*I:ℂ) • W (slash x)+(32:ℂ) • top:=by
  have E(i:Fin 4):(A (x i)+(2*I:ℂ) • W (sigma i))^2=
      A (x i^2)+(4*I*x i:ℂ) • W (sigma i)+(8:ℂ) • top:=by
    rw [pow_two,add_mul,mul_add,mul_add,←map_mul,←pow_two]
    simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,Wsigma_pair,ite_true,←add_smul]
    have H:(2*I:ℂ)*((2*I)*(-2))=8:=by linear_combination (-8:ℂ)*Complex.I_mul_I
    rw [H]
    have J:x i*(2*I)+(2*I)*x i=4*I*x i:=by ring
    have J':(2*I*x i:ℂ)+x i*(2*I)=4*I*x i:=by ring
    rw [←add_assoc] <;>module
  unfold interval
  simp_rw [E,sum_add_distrib,←map_sum]
  have H:(∑i:Fin 4,(4*I*x i:ℂ) • W (sigma i))=(4*I:ℂ) • W (slash x):=by
    simp_rw [←smul_smul,←smul_sum,sigma_sum]
  rw [H]
  unfold q
  norm_num [Fin.sum_univ_four,←add_smul]
  rw [show (4:G)*top=(4:ℂ) • top by rw [Algebra.smul_def,map_ofNat],smul_smul]
  norm_num
def nilpotent(x:Fin 4→ℂ):G:=
  (4*I/q x:ℂ) • W (slash x)+(32/q x:ℂ) • top
theorem normalized_interval(x:Fin 4→ℂ)(h:q x≠0):
    A (q x)*(1+nilpotent x)=interval x:=by
  rw [interval_read]
  unfold nilpotent
  simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_add,one_mul,mul_smul_comm,smul_smul]
  have E:(4*I/q x)*q x=4*I:=by field_simp
  have F:(32/q x)*q x=32:=by field_simp
  rw [E,F,add_assoc]
lemma nilpotent_sq(x:Fin 4→ℂ)(h:q x≠0):nilpotent x*nilpotent x=(32/q x:ℂ) • top:=by
  unfold nilpotent
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,slash_square,Wtop,top_W,top_sq,smul_zero,add_zero,zero_add]
  have H:(4*I/q x:ℂ)*((4*I/q x)*(-2*q x))=32/q x:=by
    field_simp
    linear_combination (-32:ℂ)*Complex.I_mul_I
  rw [H]
theorem nilpotent_cube(x:Fin 4→ℂ)(h:q x≠0):nilpotent x*(nilpotent x*nilpotent x)=0:=by
  rw [nilpotent_sq x h,mul_smul_comm]
  unfold nilpotent
  simp only [add_mul,smul_mul_assoc,Wtop,top_sq,smul_zero,add_zero]
#print axioms sigma_mixed
#print axioms interval_read
#print axioms normalized_interval
#print axioms nilpotent_cube
end AdS5CFT4.Protected.KonishiN1
