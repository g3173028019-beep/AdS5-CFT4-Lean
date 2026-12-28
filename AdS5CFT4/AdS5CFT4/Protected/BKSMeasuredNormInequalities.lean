import AdS5CFT4.Protected.BKSDirichletMeasuredSign
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical BigOperators
variable {N:ℕ}
def bksNormSq(F:Poly 2 N):ℝ:=(Gaussian.inner F F).re
lemma bksNorm_nonneg(F:Poly 2 N):0≤bksNormSq F:=AdS5CFT4.Perturbative.HolomorphicFterm.gaussian_nonneg _
lemma bksNorm_sub_expand(F G:Poly 2 N):bksNormSq (F-G)=bksNormSq F+bksNormSq G-(Gaussian.inner F G).re-(Gaussian.inner G F).re:=by
 unfold bksNormSq
 simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,Complex.sub_re];ring
lemma bksNorm_sub_bound(F G:Poly 2 N):bksNormSq (F-G)≤2*(bksNormSq F+bksNormSq G):=by
 have H:bksNormSq (F-G)+bksNormSq (F+G)=2*(bksNormSq F+bksNormSq G):=by
   unfold bksNormSq
   simp only [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,Complex.add_re,Complex.sub_re]
   ring
 linarith [bksNorm_nonneg (F+G)]
lemma actual_norm_sum_read{ι:Type*}[Fintype ι](A:ι→Poly 2 N):
 bksNormSq (∑i:ι,A i)=∑i:ι,∑j:ι,(Gaussian.inner (A i) (A j)).re:=by
 unfold bksNormSq
 rw [inner_sum_left]
 simp_rw [inner_sum_right,Complex.re_sum]
theorem actual_norm_sum_bound{ι:Type*}[Fintype ι](A:ι→Poly 2 N):
 bksNormSq (∑i:ι,A i)≤(Fintype.card ι:ℝ)*(∑i:ι,bksNormSq (A i)):=by
 have P:0≤∑i:ι,∑j:ι,bksNormSq (A i-A j):=sum_nonneg (fun i _=>sum_nonneg (fun j _=>bksNorm_nonneg _))
 have U:(∑i:ι,∑j:ι,bksNormSq (A i))=(Fintype.card ι:ℝ)*(∑i:ι,bksNormSq (A i)):=by simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
 have V:(∑i:ι,∑j:ι,bksNormSq (A j))=(Fintype.card ι:ℝ)*(∑i:ι,bksNormSq (A i)):=by simp only [sum_const,card_univ,nsmul_eq_mul]
 have T:(∑i:ι,∑j:ι,(Gaussian.inner (A j) (A i)).re)=∑i:ι,∑j:ι,(Gaussian.inner (A i) (A j)).re:=by rw [sum_comm]
 simp_rw [bksNorm_sub_expand,sum_sub_distrib,sum_add_distrib] at P
 rw [U,V,T] at P
 simp only [←actual_norm_sum_read] at P
 linarith
#print axioms bksNorm_sub_bound
#print axioms actual_norm_sum_bound
end AdS5CFT4.Protected.TwoLoopBPS
