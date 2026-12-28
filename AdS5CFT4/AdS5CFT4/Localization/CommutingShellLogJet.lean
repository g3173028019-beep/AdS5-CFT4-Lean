import AdS5CFT4.Localization.CommutingShellPoisson
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! # Actual derivative of the S⁵ zonal logarithmic potential
Differentiate the weighted angular logarithm under a genuinely
uniform integrable bound on every compact subdisk |q|<1.
The endpoint q=1 is deliberately treated only by a separate
domination argument. Evaluate the derivative by an exact real
polynomial division and the independently measured Poisson
kernel integral; no assumed angular log series.
-/
open Real Filter Set Finset MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingShellLogJet
open CommutingShellPolar CommutingShellPoisson

def logTerm(q t:ℝ):ℝ:=weight t*log (D q t)/2
def jet(q t:ℝ):ℝ:=weight t*(q-cos t)/D q t
def avg(q:ℝ):ℝ:=(∫t in (0:ℝ)..π,logTerm q t)/mass

theorem D_lower(q t:ℝ):(1-|q|)^2≤D q t:=by
  have H:q*cos t≤|q|:=calc
    q*cos t≤|q*cos t|:=le_abs_self _
    _=|q| * |cos t|:=abs_mul _ _
    _≤|q| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one t) (abs_nonneg _)
    _=|q|:=mul_one _
  unfold D;nlinarith only [H,sq_abs q]
theorem D_positive{q:ℝ}(Q:|q|<1)(t:ℝ):0<D q t:=
  (sq_pos_of_pos (sub_pos.mpr Q)).trans_le (D_lower q t)

theorem actual_jet{q:ℝ}(Q:|q|<1)(t:ℝ):HasDerivAt (fun x ↦logTerm x t) (jet q t) q:=by
  have P:=D_positive Q t
  have H:HasDerivAt (fun x ↦D x t) (2*(q-cos t)) q:=by
    unfold D;apply (((hasDerivAt_id q).const_mul (2:ℝ) |>.mul_const (cos t)).const_sub 1 |>.add (hasDerivAt_pow 2 q)).congr_deriv
    ring
  unfold logTerm jet
  apply (((H.log P.ne').const_mul (weight t)).div_const 2).congr_deriv
  field_simp [P.ne'] <;>ring
theorem jet_bound{q b:ℝ}(B0:0≤b)(B1:b<1)(Q:|q|≤b)(t:ℝ):‖jet q t‖≤2/(1-b)^2:=by
  have D0:0<D q t:=D_positive (Q.trans_lt B1) t
  have E':(1-b)^2≤(1-|q|)^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr Q) (show 0≤2-b-|q| by linarith)]
  have E:=E'.trans (D_lower q t)
  have W:0≤weight t∧weight t≤1:=by
    unfold weight
    refine ⟨by positivity,?_⟩
    calc sin t^4=|sin t|^4:=by rw [←abs_pow,abs_of_nonneg (by positivity:0≤sin t^4)]
      _≤1:=pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
  have H:|q-cos t|≤2:=calc _≤|q|+|cos t|:=abs_sub _ _
    _≤2:=by linarith [abs_cos_le_one t]
  unfold jet
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg W.1,abs_of_pos D0]
  calc _≤2/D q t:=div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul W.2 H (abs_nonneg _) (by norm_num:0≤(1:ℝ))]) D0.le
    _≤_:=div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (sub_pos.mpr B1)) E

theorem measured_jet{q:ℝ}(Q:|q|<1):
    HasDerivAt avg ((∫t in (0:ℝ)..π,jet q t)/mass) q:=by
  let b:ℝ:=(1+|q|)/2
  have B0:0≤b:=by unfold b;positivity
  have B1:b<1:=by unfold b;linarith
  have Qb:|q|<b:=by unfold b;linarith
  have H:Metric.ball (0:ℝ) b∈𝓝 q:=Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,Real.dist_eq] using Qb)
  have fM(y:ℝ):AEStronglyMeasurable (logTerm y) (volume.restrict (uIoc (0:ℝ) π)):=by unfold logTerm weight D;fun_prop
  have fI:IntervalIntegrable (logTerm q) volume 0 π:=by
    have C:Continuous (D q):=by unfold D;fun_prop
    have E:Continuous (logTerm q):=by
      unfold logTerm;exact ((show Continuous weight by unfold weight;fun_prop).mul (C.log (fun t ↦(D_positive Q t).ne'))).div_const 2
    exact E.intervalIntegrable _ _
  have dM:AEStronglyMeasurable (jet q) (volume.restrict (uIoc (0:ℝ) π)):=by
    have C:Continuous (D q):=by unfold D;fun_prop
    have W:Continuous (fun t:ℝ ↦weight t*(q-cos t)):=by unfold weight;fun_prop
    exact (W.div C (fun t ↦(D_positive Q t).ne')).aestronglyMeasurable
  have E:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a:=0) (b:=π)
    (μ:=volume) (F:=logTerm) (F':=jet) (bound:=fun _ ↦2/(1-b)^2) (x₀:=q) (s:=Metric.ball 0 b)
    H (Eventually.of_forall fM) fI dM
    (Eventually.of_forall (fun t _ y Y ↦jet_bound B0 B1 (show |y|≤b from (by simpa [Metric.mem_ball,Real.dist_eq] using Y : |y|<b).le) t))
    intervalIntegrable_const
    (Eventually.of_forall (fun t _ y Y ↦actual_jet (lt_trans (show |y|<b by simpa [Metric.mem_ball,Real.dist_eq] using Y) B1) t))
  unfold avg
  exact E.2.div_const mass

def p0(q:ℝ):ℝ:= -q^3/32+3*q/16+1/(2*q)-3/(16*q^3)+1/(32*q^5)
def p1(q:ℝ):ℝ:= -q^2/16+7/16-7/(16*q^2)+1/(16*q^4)
def p2(q:ℝ):ℝ:= -q/8-1/q+1/(8*q^3)
def p3(q:ℝ):ℝ:= -1/4+1/(4*q^2)
def p4(q:ℝ):ℝ:=1/(2*q)
def remainder(q:ℝ):ℝ:=(q-1)^5*(q+1)^5/(32*q^5)

theorem division{q:ℝ}(Q0:0<q)(Q1:q<1)(t:ℝ):
    jet q t=p0 q+p1 q*cos t+p2 q*cos t^2+p3 q*cos t^3+p4 q*cos t^4+remainder q*(1/D q t):=by
  have H:=D_pos Q0.le Q1 t
  unfold jet weight
  rw [show sin t^4=(sin t^2)^2 by ring,show sin t^2=1-cos t^2 by nlinarith [sin_sq_add_cos_sq t]]
  unfold p0 p1 p2 p3 p4 remainder
  field_simp [Q0.ne',H.ne']
  unfold D;ring
theorem integral_jet{q:ℝ}(Q0:0<q)(Q1:q<1):
    (∫t in (0:ℝ)..π,jet q t)=π*q*(4-q^2)/16:=by
  have CD:Continuous (D q):=by unfold D;fun_prop
  have C:Continuous (fun t:ℝ ↦1/D q t):=continuous_const.div CD (fun t ↦(D_pos Q0.le Q1 t).ne')
  have I:IntervalIntegrable (fun t ↦remainder q*(1/D q t)) volume 0 π:=(C.const_mul _).intervalIntegrable _ _
  simp_rw [division Q0 Q1]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) I]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos,
    sin_pi,sin_zero,sub_self,intervalIntegral.integral_const_mul,cos2_moment,
    intervalIntegral.integral_const_mul,cos3_moment,intervalIntegral.integral_const_mul,cos4_moment,
    intervalIntegral.integral_const_mul,poisson_integral Q0.le Q1]
  unfold p0 p1 p2 p3 p4 remainder
  have H:0<1-q^2:=by nlinarith [mul_pos (sub_pos.mpr Q1) (show 0<1+q by linarith)]
  field_simp [Q0.ne',H.ne'] <;>ring_nf
  all_goals field_simp [Q0.ne'] <;>ring

theorem integral_zero_jet:(∫t in (0:ℝ)..π,jet 0 t)=0:=by
  have H(t:ℝ):HasDerivAt (fun x ↦ -sin x^5/5) (jet 0 t) t:=by
    apply ((((hasDerivAt_sin t).pow 5).neg).div_const 5).congr_deriv
    unfold jet weight D;simp;ring
  have C:Continuous (jet 0):=by unfold jet D weight;simp;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦H t) (C.intervalIntegrable _ _)]
  simp
theorem derivative{q:ℝ}(Q0:0≤q)(Q1:q<1):
    HasDerivAt avg (2*q/3-q^3/6) q:=by
  have H:=measured_jet (show |q|<1 by rwa [abs_of_nonneg Q0])
  rcases Q0.eq_or_lt with H0|H0
  · subst q;rw [integral_zero_jet,zero_div] at H;convert H using 1 <;>norm_num
  · rw [integral_jet H0 Q1,mass_value] at H
    apply H.congr_deriv
    field_simp [pi_ne_zero] <;>ring
theorem zero :avg 0=0:=by unfold avg logTerm D;simp
theorem actual_inside{q:ℝ}(Q:0≤q)(Q1:q<1):avg q=q^2/3-q^4/24:=by
  have F:Continuous (fun x:ℝ ↦2*x/3-x^3/6):=by fun_prop
  have E:∫x in (0:ℝ)..q,2*x/3-x^3/6=avg q-avg 0:=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t T ↦by
      rw [uIcc_of_le Q] at T;exact derivative T.1 (T.2.trans_lt Q1)) (F.intervalIntegrable ..)
  have P(t:ℝ):HasDerivAt (fun x:ℝ ↦x^2/3-x^4/24) (2*t/3-t^3/6) t:=by
    apply (((hasDerivAt_pow 2 t).div_const 3).sub ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv;ring
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦P t) (F.intervalIntegrable (0:ℝ) q)
  rw [J,zero] at E
  simpa using E.symm

#print axioms measured_jet
#print axioms actual_inside
end AdS5CFT4.Localization.CommutingShellLogJet
