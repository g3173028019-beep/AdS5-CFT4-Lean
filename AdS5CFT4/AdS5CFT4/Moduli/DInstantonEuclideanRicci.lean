import AdS5CFT4.Moduli.DInstantonEuclideanConnection
/-! Genuine Ricci contraction of the conformal Euclidean ten-chart.
The four longitudinal directions plus the transverse radial direction
have eigenvalue −4/L²; the five tangent directions orthogonal to the
radial vector have +4/L². These signs are calculated before introducing
the complex self-dual five-form. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanMetric
open Real Matrix Finset
open scoped BigOperators
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian

theorem cd_sym(i j:I):cd i j=cd j i:=by unfold cd;by_cases h:i=j <;>simp_all [eq_comm]
theorem hu_sym(x:X)(i j:I):hu x i j=hu x j i:=by
  unfold hu cd
  by_cases e:i=j <;>simp_all [eq_comm] <;>ring

theorem trace_hu(x:X)(S:0<s x):(∑i,hu x i i)= -4/s x:=by
  have e(i:I):hu x i i= -w i/s x+(ds x i)^2/(2*s x^2):=by
    simp [hu,cd,pow_two]
  simp_rw [e,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_neg_distrib,weight,transverse]
  field_simp [S.ne']
  <;>ring

theorem norm_du(x:X)(S:0<s x):(∑i,du x i^2)=1/s x:=by
  unfold du
  simp_rw [div_pow,neg_sq,←Finset.sum_div]
  rw [transverse]
  field_simp [S.ne']
  <;>ring

theorem connection_trace(x:X)(p:I):(∑k,gamma x k k p)=10*du x p:=by
  unfold gamma
  simp only [cd,if_pos rfl,one_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,ite_true,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
  ring

theorem first_derivative_trace(x:X)(i j:I):
    (∑k,gammaD x k k i j)=2*hu x i j-cd i j*(∑k,hu x k k):=by
  unfold gammaD
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [cd,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,ite_true]
  rw [hu_sym x j i]
  ring

theorem second_derivative_trace(x:X)(i j:I):
    (∑k,gammaD x j k i k)=10*hu x i j:=by
  unfold gammaD cd
  simp only [if_pos rfl,one_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,ite_true,Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
  ring

theorem first_quadratic_trace(x:X)(i j:I):
    (∑k,∑p,gamma x k k p*gamma x p i j)=10*(2*du x i*du x j-cd i j*(∑p,du x p^2)):=by
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,connection_trace]
  rw [show (∑p,10*du x p*gamma x p i j)=10*∑p,du x p*gamma x p i j by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;ring]
  congr 1
  simp only [gamma,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have e:∑p,du x p*(cd i j*du x p)=cd i j*∑p,du x p^2:=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro p _;ring
  rw [e]
  simp only [cd,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,ite_true]
  ring

theorem second_quadratic_trace(x:X)(i j:I):
    (∑k,∑p,gamma x k j p*gamma x p i k)=12*du x i*du x j-2*cd i j*(∑p,du x p^2):=by
  unfold gamma
  simp only [sub_mul,mul_sub,add_mul,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [cd,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul]
  split_ifs <;>simp_all <;>ring

def actualRicci(L:ℝ)(x:X)(i j:I):ℝ:=
  (∑k,(derivative k (fun x=>actualGamma L x k i j) x-derivative j (fun x=>actualGamma L x k i k) x))+
  (∑k,∑p,(actualGamma L x k k p*actualGamma L x p i j-actualGamma L x k j p*actualGamma L x p i k))

theorem conformal_Ricci_actual {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(i j:I):
    actualRicci L x i j= -8*hu x i j-cd i j*(∑k,hu x k k)+8*(du x i*du x j-cd i j*(∑k,du x k^2)):=by
  unfold actualRicci
  simp only [actual_GammaD lp S,gamma_actual lp S,Finset.sum_sub_distrib]
  rw [first_derivative_trace,second_derivative_trace,first_quadratic_trace,second_quadratic_trace]
  ring

theorem physical_Ricci {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(i j:I):
    actualRicci L x i j=(8*w i-4)*cd i j/s x-2*ds x i*ds x j/s x^2:=by
  rw [conformal_Ricci_actual lp S,trace_hu x S,norm_du x S]
  unfold hu du
  field_simp [S.ne']
  <;>ring
#print axioms conformal_Ricci_actual
#print axioms physical_Ricci
end AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanMetric
