import AdS5CFT4.Gauge.KIChargedScalarPotential
/-! New strictly positive scalar gravitational deformation
on the actual subextremal charged RN5 parameter range
0≤A=Q²≤5/3, all finite m=k²>0. This is only a sufficient
domain, not an instability claim outside it. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Set
def v(c u:ℝ):ℝ:=1+c*u^2
def dv(c u:ℝ):ℝ:=2*c*u
def vv(c u:ℝ):ℝ:=dv c u/v c u
theorem v_pos {c:ℝ}(hc:0≤c)(u:ℝ):0<v c u:=by unfold v;positivity
theorem v_jet(c u:ℝ):HasDerivAt (v c) (dv c u) u:=by
  unfold v dv
  convert (((hasDerivAt_pow 2 u).const_mul c).const_add 1) using 1 <;>ring
theorem dv_jet(c u:ℝ):HasDerivAt (dv c) (2*c) u:=by
  unfold dv
  simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2*c)
def gnew(a e c u:ℝ):ℝ:=g a e u+vv c u
def dgnew(a e c u:ℝ):ℝ:=dg a e u+2*c/v c u-(vv c u)^2
theorem gnew_jet {a e c u:ℝ}(hc:0≤c)(hu:0<u)(hH:H a e u≠0):
    HasDerivAt (gnew a e c) (dgnew a e c u) u:=by
  apply ((g_jet hu hH).add ((dv_jet c u).div (v_jet c u) (v_pos hc u).ne')).congr_deriv
  unfold dgnew vv
  field_simp [(v_pos hc u).ne']
  ring
def Snew(P:Parameters)(a e c u:ℝ):ℝ:=black P u*gnew a e c u
def Sdnew(P:Parameters)(a e c u:ℝ):ℝ:=blackD P u*gnew a e c u+black P u*dgnew a e c u
theorem Snew_jet(P:Parameters){a e c u:ℝ}(hc:0≤c)(hu:0<u)(hH:H a e u≠0):
    HasDerivAt (Snew P a e c) (Sdnew P a e c u) u:=
  (black_jet P u).fun_mul (gnew_jet hc hu hH)
def certificate(P:Parameters)(u:ℝ):ℝ:=
  P.m^2+P.m*u^2*(12+12*A P-2*P.d-16*A P*u^2)+
    P.d*(16+24*(1+A P)*u^4-48*A P*u^6)
def effMinus(P:Parameters)(u:ℝ):ℝ:=
  black P u*P.m*u^2*certificate P u/(H P.m P.d u*(4+P.m*u^2))
def effPlus(P:Parameters)(u:ℝ):ℝ:=eff P 1 (-P.t) u
theorem algebra_improvement(P:Parameters){u:ℝ}(hu:0<u):
    eff P P.m P.d u+black P u*(Sd P P.m P.d u-Sdnew P P.m P.d (P.m/4) u)
      +S P P.m P.d u^2-Snew P P.m P.d (P.m/4) u^2=effMinus P u:=by
  have NH: H P.m P.d u≠0:=(minus_H_pos P u).ne'
  have NV: v (P.m/4) u≠0:=(v_pos (by linarith [P.hm]) u).ne'
  have NM: 4+P.m*u^2≠0:=by have hm:=P.hm;positivity
  unfold eff Sd S Sdnew Snew gnew dgnew g dg vv dv effMinus certificate
  unfold v at NV ⊢
  field_simp [NH,NV,NM,hu.ne']
  unfold black blackD H
  rw [C_eq]
  ring
theorem minus_improved(P:Parameters){u:ℝ}(hu:0<u):
    potentialMinus P u-black P u*Sdnew P P.m P.d (P.m/4) u
      -Snew P P.m P.d (P.m/4) u^2=effMinus P u:=by
  have E:=minus_deformation P hu
  have R:=algebra_improvement P hu
  linarith
theorem plus_unchanged(P:Parameters){u:ℝ}(hu:0<u)(hH:H 1 (-P.t) u≠0):
    potentialPlus P u-black P u*Sdnew P 1 (-P.t) 0 u
      -Snew P 1 (-P.t) 0 u^2=effPlus P u:=by
  simpa [effPlus,Sdnew,Snew,gnew,dgnew,vv,dv,v,Sd,S] using plus_deformation P hu hH
theorem t_bound(P:Parameters)(hA:A P<2):6*P.t<1:=by
  have D:=d_lower P
  have E:0<P.d*(1-6*P.t):=by
    unfold A at D hA
    nlinarith only [D,hA]
  exact (sub_pos.mp ((mul_pos_iff_of_pos_left P.hd).mp E))
theorem certificate_split(P:Parameters)(u:ℝ):
    certificate P u=
      P.m^2*(1-2*P.t*u^2)+P.m*u^2*(10-6*A P+16*A P*(1-u^2))+
      P.d*(16*(1-u^4)+8*(5-3*A P)*u^4+48*A P*u^4*(1-u^2)):=by
  unfold certificate
  have E:P.d=1+A P+P.m*P.t:=by
    unfold A;linarith only [P.physical]
  linear_combination -2*P.m*u^2*E
theorem certificate_positive(P:Parameters)(hA:A P≤5/3){u:ℝ}(hu:u∈exterior):
    0<certificate P u:=by
  have h2:u^2<1:=pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have h4:u^4<1:=pow_lt_one₀ hu.1.le hu.2 (by norm_num)
  have T:=t_bound P (by linarith)
  have t2:0<1-2*P.t*u^2:=by
    nlinarith only [T,mul_nonneg P.ht (sub_nonneg.mpr h2.le)]
  have C0:0< P.m^2*(1-2*P.t*u^2):=mul_pos (sq_pos_of_pos P.hm) t2
  have C1:0≤10-6*A P+16*A P*(1-u^2):=
    add_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (A_nn P)) (sub_nonneg.mpr h2.le))
  have C2:0≤16*(1-u^4)+8*(5-3*A P)*u^4+48*A P*u^4*(1-u^2):=by
    apply add_nonneg
    · exact add_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (A_nn P)) (by positivity)) (by linarith)
  rw [certificate_split]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg C0
    (mul_nonneg (mul_nonneg P.hm.le (sq_nonneg u)) C1)) (mul_nonneg P.hd.le C2)
theorem chosen_minus_positive(P:Parameters)(hA:A P≤5/3){u:ℝ}(hu:u∈exterior):
    0<effMinus P u:=by
  have B:=black_pos P (by linarith) hu
  have C:=certificate_positive P hA hu
  have H0:=minus_H_pos P u
  have hm:=P.hm
  unfold effMinus
  exact div_pos (mul_pos (mul_pos (mul_pos B hm) (sq_pos_of_pos hu.1)) C)
    (mul_pos H0 (by positivity))
theorem chosen_plus_positive(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    0<effPlus P u:=by
  have B:=black_pos P hA hu
  have H0:=plus_H_pos P hA hu
  have hm:=P.hm
  have E:0<1-2*(-P.t)*u^2:=by nlinarith only [mul_nonneg P.ht (sq_nonneg u)]
  exact div_pos (mul_pos (mul_pos B hm) E) H0
#print axioms minus_improved
#print axioms certificate_positive
#print axioms chosen_minus_positive
#print axioms chosen_plus_positive
end AdS5CFT4.Gauge.KICharged
