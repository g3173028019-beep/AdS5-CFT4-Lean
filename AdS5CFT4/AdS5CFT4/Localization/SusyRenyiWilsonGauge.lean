import AdS5CFT4.Localization.PlanarDefect
/-! Crossley–Dyer–Sonner 1409.0542 Sec 2: the supplied
strong-N4-ellipsoid saddle has endpoint μ=√λ Q/(4π),
Q=√q+1/√q and measured Wilson insertion exp(-2π√q x).
Use its actual density integral, not the tuned-mass exact
ellipsoid branch. The strong saddle input is distinguished
from the following independently computed Laplace integral
and its strict asymptotic. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.SusyRenyiWilson
def width (l q:ℝ):ℝ:=sqrt l*(sqrt q+1/sqrt q)/(4*π)
def ellipsoidW (l q:ℝ):ℝ:=
  let m:=width l q
  (2/(π*m^2))*∫x in -m..m,sqrt (m^2-x^2)*exp (-2*π*sqrt q*x)
def effective(l q:ℝ):ℝ:=(q+1)/2*sqrt l
theorem width_pos{l q:ℝ}(L:0<l)(Q:0<q):0<width l q:=by unfold width;positivity
theorem width_effective{l q:ℝ}(Q:0<q):2*π*sqrt q*width l q=effective l q:=by
  unfold width effective
  have S:=sq_sqrt Q.le
  field_simp [pi_ne_zero,(sqrt_pos.mpr Q).ne']
  nlinarith only [congrArg (fun y:ℝ↦sqrt l*y) S]
theorem actual_ellipsoid{l q:ℝ}(L:0<l)(Q:0<q):
    ellipsoidW l q=planarL (effective l q):=by
  let m:=width l q
  let g:=fun x:ℝ↦sqrt (m^2-x^2)*exp (-2*π*sqrt q*x)
  have M:0<m:=width_pos L Q
  have E:2*π*sqrt q*m=effective l q:=width_effective Q
  have H:=intervalIntegral.integral_comp_mul_deriv (a:=(-2:ℝ)) (b:=2)
    (f:=fun y:ℝ↦(-m/2)*y) (f':=fun _↦ -m/2) (g:=g)
    (fun y _↦by simpa using (hasDerivAt_id y).const_mul (-m/2))
    (by fun_prop) (by unfold g;fun_prop)
  have J (y:ℝ):g ((-m/2)*y)*(-m/2)=
      -(m^2/4)*(sqrt (4-y^2)*exp (effective l q/2*y)):=by
    unfold g
    rw [show m^2-((-m/2)*y)^2=(m/2)^2*(4-y^2) by ring,
      sqrt_mul (sq_nonneg (m/2)),sqrt_sq (by positivity : 0≤m/2)]
    rw [show -2*π*sqrt q*(-m/2*y)=effective l q/2*y by rw [←E];ring]
    ring
  simp_rw [Function.comp_apply,J,intervalIntegral.integral_const_mul] at H
  rw [show -m/2*(-2)=m by ring,show -m/2*2= -m by ring,intervalIntegral.integral_symm (f:=g) (-m) m] at H
  unfold ellipsoidW planarL semicircle
  change 2/(π*m^2)*(∫x in -m..m,g x)=1/(2*π)*(∫y in (-2:ℝ)..2,sqrt (4-y^2)*exp (effective l q/2*y))
  have K:(∫x in -m..m,g x)=m^2/4*(∫y in (-2:ℝ)..2,sqrt (4-y^2)*exp (effective l q/2*y)):=by linarith [H]
  rw [K]
  generalize (∫y in (-2:ℝ)..2,sqrt (4-y^2)*exp (effective l q/2*y))=Z
  field_simp [M.ne',pi_ne_zero]
  <;>ring
theorem circle_log_leading:
    Tendsto (fun t:ℝ↦log (planarL t)/t) atTop (𝓝 1):=by
  have M:=planar_strong_edge.log (show sqrt (2/π)≠0 by positivity)
  have A:=M.div_atTop tendsto_id
  have B:=(Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (3/2:ℝ)
  have T:=(A.sub B).add_const (1:ℝ)
  simp only [mul_zero,sub_zero,zero_add] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t T0
  change log (t*sqrt t*exp (-t)*besselRatio ((t/2)^2))/t-(3/2)*(log t/t)+1=_
  rw [←semicircle_laplace,←planarL,Real.log_mul (by positivity) (planarL_pos t).ne',
      Real.log_mul (by positivity) (exp_ne_zero _),Real.log_mul T0.ne' (sqrt_pos.mpr T0).ne',
      Real.log_sqrt T0.le,Real.log_exp]
  field_simp [T0.ne']
  <;>ring
theorem effective_top{q:ℝ}(Q:0<q):Tendsto (fun l↦effective l q) atTop atTop:=by
  unfold effective
  exact tendsto_sqrt_atTop.const_mul_atTop (by positivity)
theorem ellipsoid_log_leading{q:ℝ}(Q:0<q):
    Tendsto (fun l:ℝ↦log (ellipsoidW l q)/sqrt l) atTop (𝓝 ((q+1)/2)):=by
  have T:=((circle_log_leading.comp (effective_top Q)).const_mul ((q+1)/2))
  simp only [mul_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l L
  rw [actual_ellipsoid L Q]
  change (q+1)/2*(log (planarL (effective l q))/effective l q)=_
  unfold effective
  field_simp [(sqrt_pos.mpr L).ne',show q+1≠0 by positivity]
def defectRenyi(l q:ℝ):ℝ:=(log (ellipsoidW l q)-q*log (ellipsoidW l 1))/(1-q)
theorem actual_sre_leading{q:ℝ}(Q:0<q)(N:q≠1):
    Tendsto (fun l:ℝ↦defectRenyi l q/sqrt l) atTop (𝓝 (1/2)):=by
  have T:=((ellipsoid_log_leading Q).sub
    ((ellipsoid_log_leading (q:=1) zero_lt_one).const_mul q)).div_const (1-q)
  rw [show ((q+1)/2-q*((1+1)/2))/(1-q)=(1/2:ℝ) by
    field_simp [sub_ne_zero.mpr N.symm];ring] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l L
  unfold defectRenyi
  field_simp [(sqrt_pos.mpr L).ne',sub_ne_zero.mpr N.symm]
  <;>ring
#print axioms actual_ellipsoid
#print axioms circle_log_leading
#print axioms actual_sre_leading
end AdS5CFT4.Localization.SusyRenyiWilson
