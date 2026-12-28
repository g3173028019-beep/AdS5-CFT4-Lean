import AdS5CFT4.Localization.CircleImageKernel
/-! Genuine Feynman parameter for one AdS5 Δ2 leg and one AdS2
h=1 leg on the straight F1. The positive denominator avoids the
A=B singularity of elementary partial fraction formulae. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.MixedF1

def den(A B u:ℝ):ℝ:=u*A+(1-u)*B
def fp(A B u:ℝ):ℝ:=2*u/(den A B u)^3
def primitive(A B u:ℝ):ℝ:=u^2/(B*(den A B u)^2)
theorem den_pos{A B:ℝ}(P:0<A)(Q:0<B){u:ℝ}(H:u∈Icc (0:ℝ) 1):0<den A B u:=by
  unfold den
  rcases eq_or_lt_of_le H.1 with E|E
  · rw [←E];simpa using Q
  · exact add_pos_of_pos_of_nonneg (mul_pos E P) (mul_nonneg (sub_nonneg.mpr H.2) Q.le)
theorem primitive_D{A B:ℝ}(P:0<A)(Q:0<B){u:ℝ}(H:u∈Icc (0:ℝ) 1):
    HasDerivAt (primitive A B) (fp A B u) u:=by
  have D:HasDerivAt (den A B) (A-B) u:=by
    unfold den
    convert ((hasDerivAt_id' u).mul_const A).add (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)).mul_const B) using 1
    <;> ring
  have E:0<den A B u:=den_pos P Q H
  have C:=((hasDerivAt_pow 2 u).div (((D.pow 2).const_mul B)) (mul_ne_zero Q.ne' (pow_ne_zero _ E.ne')))
  convert C using 1
  · rfl
  · unfold fp
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Pi.pow_apply]
    field_simp [Q.ne',E.ne']
    unfold den;ring
theorem fp_cont{A B:ℝ}(P:0<A)(Q:0<B):ContinuousOn (fp A B) (Icc 0 1):=by
  have C:Continuous (den A B):=by unfold den;fun_prop
  exact (continuous_const.mul continuous_id).continuousOn.div (C.pow 3).continuousOn (fun u H↦by change den A B u^3≠0;exact pow_ne_zero 3 (den_pos P Q H).ne')
theorem actual_param {A B:ℝ}(P:0<A)(Q:0<B):
    (∫u:ℝ in Ioo 0 1,fp A B u)=1/(A^2*B):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have E:IntervalIntegrable (fp A B) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fp_cont P Q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu↦primitive_D P Q (by simpa [uIcc_of_le zero_le_one] using hu))
      E]
  unfold primitive den
  norm_num;ring

def legA(r z t:ℝ):ℝ:=z^2+t^2+r^2
def legB(a z t:ℝ):ℝ:=z^2+(t-a)^2
def mass(r a u:ℝ):ℝ:=u*(r^2+(1-u)*a^2)
theorem mass_pos{r:ℝ}(R:0<r)(a:ℝ){u:ℝ}(U:u∈Ioo 0 1):0 < mass r a u:=by
  unfold mass
  exact mul_pos U.1 (add_pos_of_pos_of_nonneg (sq_pos_of_pos R) (mul_nonneg (sub_nonneg.mpr U.2.le) (sq_nonneg a)))
theorem square_complete(r a z t u:ℝ):
    den (legA r z t) (legB a z t) u=z^2+(t-(1-u)*a)^2+mass r a u:=by
  unfold den legA legB mass;ring
#print axioms actual_param
#print axioms square_complete
end AdS5CFT4.Localization.MixedF1
