import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Exact finite difference of the actual noncommuting
exponential, derived by the physical two-sided interpolating
product. No expansion in commutators, spectral gap, or
simultaneous diagonalizability is assumed. -/
noncomputable section
open NormedSpace MeasureTheory intervalIntegral
namespace AdS5CFT4.SUSY.RadialDuhamel
variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][NormedAlgebra ℚ A][CompleteSpace A]

def kernel(X Y Z:A)(s:ℝ):A:=exp ((1-s) • X)*Y*exp (s • Z)
def insert(X Y Z:A):A:=∫s in (0:ℝ)..1,kernel X Y Z s

lemma kernel_continuous(X Y Z:A):Continuous (kernel X Y Z):=by
  unfold kernel
  have P:Continuous (fun u:ℝ=>(1-u) • X):=(continuous_const.sub continuous_id).smul continuous_const
  have Q:Continuous (fun u:ℝ=>u • Z):=continuous_id.smul continuous_const
  exact ((exp_continuous.comp P).mul continuous_const).mul (exp_continuous.comp Q)

theorem actual_interpolating_derivative(X Z:A)(s:ℝ):
    HasDerivAt (fun u:ℝ=>exp ((1-u) • X)*exp (u • Z))
      (-kernel X (X-Z) Z s) s:=by
  have L:HasDerivAt (fun u:ℝ=>1-u) (-1) s:=by
    exact (hasDerivAt_id s).const_sub 1
  have D:=(hasDerivAt_exp_smul_const X (1-s)).scomp s L
  have E:=hasDerivAt_exp_smul_const' Z s
  have D':HasDerivAt (fun u:ℝ=>exp ((1-u) • X)) (-(exp ((1-s) • X)*X)) s:=by
    simpa only [Function.comp_def,neg_smul,one_smul] using D
  convert D'.mul E using 1
  unfold kernel
  rw [mul_sub,sub_mul]
  noncomm_ring

theorem actual_exponential_difference(X Z:A):
    exp X-exp Z=insert X (X-Z) Z:=by
  have h:IntervalIntegrable (fun s:ℝ=> -kernel X (X-Z) Z s) volume 0 1:=
    (kernel_continuous X (X-Z) Z).neg.intervalIntegrable _ _
  have D:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _=>actual_interpolating_derivative X Z s) h
  rw [intervalIntegral.integral_neg] at D
  simp only [sub_self,zero_smul,exp_zero,one_mul,mul_one,sub_zero,one_smul] at D
  unfold insert
  rw [←neg_sub,←D,neg_neg]

#print axioms actual_exponential_difference
end AdS5CFT4.SUSY.RadialDuhamel
