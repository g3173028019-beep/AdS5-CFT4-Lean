import AdS5CFT4.Localization.WilsonDoubleScaleLimitAverage
import AdS5CFT4.Localization.StrongCoupling
import AdS5CFT4.Localization.Center
/-! True Bessel edge ratio under the exact critical tilt, supplying
the exponential factor that would be missed by evaluating the
falling-factorial correction just at its unshifted mode. -/
open Filter Real Finset
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WilsonDoubleScale
variable {a:ℕ→ℝ}{c:ℝ}
def edgeVal(a:ℝ):ℝ:=2*a*sqrt (2*a)*exp (-2*a)*Z a
def pref(n:ℕ)(a:ℝ):ℝ:=exp (a^2/n)*Z (tilted n a)/Z a
def expShift(n:ℕ)(a:ℝ):ℝ:=a^2/n+2*(tilted n a-a)
theorem edgeVal_limit:Tendsto edgeVal atTop (𝓝 (sqrt (2/π))):=by
  have T:=planar_strong_edge.comp (tendsto_id.atTop_mul_const (by norm_num : 0<(2:ℝ)))
  refine T.congr ?_
  intro a;unfold edgeVal Z
  change (a*2)*sqrt (a*2)*exp (-(a*2))*besselRatio (((a*2)/2)^2)=_
  rw [show a*2=2*a by ring,show 2*a/2=a by ring,neg_mul]
theorem exp_third(x:ℝ):|exp x-1-x-x^2/2|≤|x|^3*exp |x|:=by
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 3
  have E:((exp x-1-x-x^2/2:ℝ):ℂ)=
      Complex.exp (x:ℂ)-∑m∈range 3,(x:ℂ)^m/(m.factorial:ℂ):=by
    norm_num [sum_range_succ,Complex.ofReal_exp]
    ring
  rw [←E,Complex.norm_real,Complex.norm_real] at H
  simpa [Real.norm_eq_abs] using H
theorem shift_exp_limit (H:Regime a c):
    Tendsto (fun n:ℕ↦expShift n (a n)) atTop (𝓝 (c/4)):=by
  have T:=H.cube.div_const 4
  suffices R:Tendsto (fun n:ℕ↦expShift n (a n)-(a n)^3/(n:ℝ)^2/4) atTop (𝓝 0) by
    simpa using R.add T
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have U:Tendsto (fun n:ℕ↦(a n)^3/(n:ℝ)^2*(a n/n)/4*exp (a n/(2*n))) atTop (𝓝 0):=by
    have V: Tendsto (fun n:ℕ↦exp (a n/(2*n))) atTop (𝓝 1):=by
      have W:=((ratio_zero H).div_const 2).rexp
      norm_num at W
      refine W.congr ?_
      intro n;congr 1;ring
    simpa using (((H.cube.mul (ratio_zero H)).div_const 4).mul V)
  apply squeeze_zero' (Eventually.of_forall (fun n↦abs_nonneg _)) _ U
  filter_upwards [eventually_ge_atTop 1,H.high.eventually_gt_atTop (0:ℝ)] with n N A
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  let x:ℝ:=-a n/(2*n)
  have X:x≤0:=by unfold x;rw [neg_div];exact neg_nonpos.mpr (by positivity)
  have R:=exp_third x
  have E:expShift n (a n)-(a n)^3/(n:ℝ)^2/4=
      2*a n*(exp x-1-x-x^2/2):=by
    unfold expShift tilted x
    ring
  rw [E,abs_mul,abs_of_nonneg (show 0≤2*a n by positivity)]
  apply (mul_le_mul_of_nonneg_left R (by positivity)).trans
  rw [abs_of_nonpos X,show -x=a n/(2*n) by unfold x;ring]
  ring_nf
  exact le_rfl
theorem pref_identity {n:ℕ}(N:0<n){a:ℝ}(A:0<a):
    pref n a=exp (expShift n a)*(edgeVal (tilted n a)/edgeVal a)/
       (exp (-a/(2*n))*sqrt (exp (-a/(2*n)))):=by
  let r:=exp (-a/(2*n))
  let b:=tilted n a
  have R:0<r:=exp_pos _
  have B:0<b:=by unfold b tilted;positivity
  have AZ:=z_pos a
  have BZ:=z_pos b
  have S:sqrt (2*b)=sqrt (2*a)*sqrt r:=by
    unfold b tilted r
    rw [show 2*(a*exp (-a/(2*n)))=2*a*exp (-a/(2*n)) by ring,Real.sqrt_mul (by positivity)]
  unfold pref expShift
  change exp (a^2/n)*Z b/Z a=exp (a^2/n+2*(b-a))*(edgeVal b/edgeVal a)/(r*sqrt r)
  have Q:b=a*r:=rfl
  have Z1:0<sqrt (2*a):=by positivity
  have Z2:0<sqrt r:=by positivity
  have HR:edgeVal b/edgeVal a=r*sqrt r*(exp (-2*b)/exp (-2*a))*(Z b/Z a):=by
    unfold edgeVal
    rw [S,Q]
    field_simp [AZ.ne',Z1.ne',A.ne',exp_ne_zero]
    <;> ring
  rw [HR]
  have E:exp (a^2/n+2*(b-a))* (exp (-2*b)/exp (-2*a))=exp (a^2/n):=by
    rw [←exp_sub,←exp_add];congr 1;ring
  rw [show exp (a^2/n+2*(b-a))*(r*sqrt r*(exp (-2*b)/exp (-2*a))*(Z b/Z a))/(r*sqrt r)=
    (exp (a^2/n+2*(b-a))*(exp (-2*b)/exp (-2*a)))*(Z b/Z a) by field_simp [R.ne',Z2.ne'] <;> ring,
    E]
  ring
theorem pref_limit (H:Regime a c):Tendsto (fun n:ℕ↦pref n (a n)) atTop (𝓝 (exp (c/4))):=by
  have E:=(shift_exp_limit H).rexp
  have A:=edgeVal_limit.comp H.high
  have B:=edgeVal_limit.comp (tilt_high H)
  have P:0<sqrt (2/π):=by positivity
  have R:=tiltRatio H
  have S:=R.sqrt
  have T:Tendsto (fun n:ℕ↦exp (expShift n (a n))*(edgeVal (tilted n (a n))/edgeVal (a n))/
      (exp (-a n/(2*n))*sqrt (exp (-a n/(2*n))))) atTop (𝓝 (exp (c/4))):=by
    have V:=(E.mul (B.div A P.ne')).div (R.mul S) (by norm_num)
    simp only [div_self P.ne',mul_one,sqrt_one,div_one,Function.comp_def] at V
    exact V
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1,H.high.eventually_gt_atTop (0:ℝ)] with n N A
  exact (pref_identity (by omega) A).symm
theorem actual_ratio (H:Regime a c):
    Tendsto (fun n:ℕ↦wilson n (sqrt ((a n)^2/n))/Z (a n)) atTop (𝓝 (exp (c/12))):=by
  have V:=(pref_limit H).mul (average_limit H)
  rw [←exp_add,show c/4 + -c/6=c/12 by ring] at V
  refine V.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  have Q:=z_pos (tilted n (a n))
  unfold pref average
  rw [actual_tilt (by omega : 0<n)]
  field_simp [Q.ne', (z_pos (a n)).ne']
  <;> ring
theorem actual_ratioSU (H:Regime a c):
    Tendsto (fun n:ℕ↦wilsonSU n (sqrt ((a n)^2/n))/Z (a n)) atTop (𝓝 (exp (c/12))):=by
  have F:Tendsto (fun n:ℕ↦exp (-(a n/n)^2/2)) atTop (𝓝 1):=by
    simpa using (((ratio_zero H).pow 2).neg.div_const 2).rexp
  have T:=F.mul (actual_ratio H)
  simp only [one_mul] at T
  refine T.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n N
  have P:0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  rw [wilsonSU_factor n (by omega),sq_sqrt (by positivity)]
  rw [show -(a n/n)^2/2= -((a n)^2/n)/(2*n) by ring]
  ring
#print axioms actual_ratio
#print axioms actual_ratioSU
end AdS5CFT4.Localization.WilsonDoubleScale
