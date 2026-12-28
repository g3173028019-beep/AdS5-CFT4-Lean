import AdS5CFT4.Gauge.MassThermalEulerIntegral
/-! Euler integration-by-parts in the true angular-parameter
integration variable. This proves the hypergeometric differential
equation for the actual integrals, independently of the quoted
thermal mass-deformation scalar mode solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set MeasureTheory Filter
open scoped Topology

def certificate(a t u:ℝ):ℝ:=
  u^a*(1-u)^(1-a)*(1-t*u)^(-(a+1))
def certificateD(a t u:ℝ):ℝ:=
  -(t*(1-t)*(a+1)*kernel a 2 t u+
     (1-(2*a+1)*t)*kernel a 1 t u-a*kernel a 0 t u)
lemma certificate_jet(a:ℝ){t u:ℝ}(ht:t<1)(hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (certificate a t) (certificateD a t u) u:=by
  have U:0<u:=hu.1
  have V:0<1-u:=sub_pos.mpr hu.2
  have W:=SphereShape.base_pos ht.le hu
  have D:HasDerivAt (fun u:ℝ=>1-t*u) (-t) u:=by
    simpa [mul_comm t] using ((hasDerivAt_id u).const_mul t).const_sub 1
  have H:=(Real.hasDerivAt_rpow_const (p:=a) (Or.inl U.ne')).mul
      ((Real.hasDerivAt_rpow_const (p:=1-a) (Or.inl V.ne')).comp u ((hasDerivAt_id u).const_sub 1))
  have J:=H.mul (((Real.hasDerivAt_rpow_const (p:=-(a+1)) (Or.inl W.ne')).comp u D))
  apply J.congr_deriv
  unfold certificateD kernel
  norm_num
  have A1:u^a=u^(a-1)*u:=by
    calc
      u^a=u^(a-1+1):=by congr 1;ring
      _= _:=by rw [rpow_add U,rpow_one]
  have A2:u^(a-1+1)=u^(a-1)*u:=by rw [rpow_add U,rpow_one]
  have A3:u^(a-1+2)=u^(a-1)*u^2:=by rw [rpow_add U,rpow_two]
  have B1:(1-u)^(1-a)=(1-u)^(-a)*(1-u):=by
    rw [show 1-a= -a+1 by ring,rpow_add V,rpow_one]
  have B2:(1-u)^(1-a-1)=(1-u)^(-a):=by congr 1;ring
  have C1:(1-t*u)^(-(a+1))=(1-t*u)^(-a)/(1-t*u):=by
    rw [show -(a+1)= -a+(-1) by ring,rpow_add W,rpow_neg_one,div_eq_mul_inv]
  have C2:(1-t*u)^(-(a+1)-1)=(1-t*u)^(-a)/(1-t*u)^2:=by
    rw [show -(a+1)-1= -a+(-2) by ring,rpow_add W,
       show (1-t*u)^(-2:ℝ)=((1-t*u)^2)⁻¹ by rw [rpow_neg W.le,rpow_two],div_eq_mul_inv]
  have C3:(1-t*u)^(-(a+2))=(1-t*u)^(-a)/(1-t*u)^2:=by
    rw [←C2]
    congr 1
    ring
  simp only [show -1 + -a = -(a+1) by ring,show -2 + -a= -(a+2) by ring]
  simp only [A1,B1,B2,C1,C2,A2,A3,C3]
  set K:ℝ:=1-t*u
  have KN:K≠0:=W.ne'
  field_simp [KN,pow_ne_zero 2 KN]
  dsimp [K]
  ring

lemma certificate_cont {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1):
    ContinuousOn (certificate a t) (Icc (0:ℝ) 1):=by
  intro u hu
  have W:0<1-t*u:=by
    have J:=mul_le_mul_of_nonneg_right ht.le hu.1
    rcases lt_or_eq_of_le hu.2 with U|U
    · linarith
    · rw [U,mul_one];linarith
  have A:ContinuousAt (fun u:ℝ=>u^a) u:=
    continuousAt_id.rpow_const (Or.inr (by linarith))
  have B:ContinuousAt (fun u:ℝ=>(1-u)^(1-a)) u:=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr (by linarith))
  have C:ContinuousAt (fun u:ℝ=>(1-t*u)^(-(a+1))) u:=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const (Or.inl W.ne')
  exact ((A.mul B).mul C).continuousWithinAt

theorem actual_euler_equation {a t:ℝ}(ha:0<a)(ha1:a<1)(ht:t<1):
    t*(1-t)*(a+1)*integralMode a 2 t+(1-(2*a+1)*t)*integralMode a 1 t-a*integralMode a 0 t=0:=by
  have I2:=kernel_integrable ha ha1 ht 2
  have I1:=kernel_integrable ha ha1 ht 1
  have I0:=kernel_integrable ha ha1 ht 0
  have I:Integrable (certificateD a t) mu:=
    (((I2.const_mul (t*(1-t)*(a+1))).add (I1.const_mul (1-(2*a+1)*t))).sub
      (I0.const_mul a)).neg
  have J:IntervalIntegrable (certificateD a t) volume 0 1:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    rw [←integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact I
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (certificate_cont ha ha1 ht) (fun u hu=>certificate_jet a ht hu) J
  have Z0:certificate a t 0=0:=by
    unfold certificate
    rw [zero_rpow (by linarith : a≠0),zero_mul,zero_mul]
  have Z1:certificate a t 1=0:=by
    unfold certificate
    rw [sub_self,zero_rpow (by linarith : 1-a≠0),mul_zero,zero_mul]
  rw [Z1,Z0,sub_zero,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at F
  change (∫u,certificateD a t u ∂mu)=0 at F
  unfold certificateD at F
  have I21:Integrable (fun u=>t*(1-t)*(a+1)*kernel a 2 t u+
      (1-(2*a+1)*t)*kernel a 1 t u) mu:=(I2.const_mul _).add (I1.const_mul _)
  rw [integral_neg,integral_sub I21 (I0.const_mul _),
      integral_add (I2.const_mul _) (I1.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at F
  exact neg_eq_zero.mp F

#print axioms certificate_jet
#print axioms actual_euler_equation
end AdS5CFT4.Gauge.MassThermal
