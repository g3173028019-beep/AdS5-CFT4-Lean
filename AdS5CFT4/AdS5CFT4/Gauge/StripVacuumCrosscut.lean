import AdS5CFT4.Gauge.StripVacuumKernel
/-! Actual geometric calibration for a crosscut of the connected
two-strip wedge. The centered strip foliation is x=s Tail(t),
z=st, t=z/s. For every genuine smooth lifted curve with 0<t<1,
the original area is bounded by L³|s′|/s³. This derives a lower
bound for selected transverse-invariant cut curves, not a claim
about arbitrary non-invariant surfaces or global RT selection. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set MeasureTheory Filter
open scoped Topology Interval
def chartX (s t:ℝ):ℝ:=s*tail t
def chartZ (s t:ℝ):ℝ:=s*t
def chartDX (s t ds dt:ℝ):ℝ:=ds*tail t-s*slope t*dt
def chartDZ (s t ds dt:ℝ):ℝ:=ds*t+s*dt
theorem chart_jet {S T:ℝ→ℝ}{a ds dt:ℝ}(H:HasDerivAt S ds a)(J:HasDerivAt T dt a)
    (ht:T a∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>chartX (S x) (T x)) (chartDX (S a) (T a) ds dt) a ∧
    HasDerivAt (fun x=>chartZ (S x) (T x)) (chartDZ (S a) (T a) ds dt) a:=by
  constructor
  · unfold chartX chartDX
    apply (H.fun_mul ((tail_jet ht).comp a J)).congr_deriv
    simp only [Function.comp_apply]
    ring
  · exact H.fun_mul J
theorem chart_linear (s t ds dt:ℝ):
    chartDX s t ds dt+slope t*chartDZ s t ds dt=(tail t+t*slope t)*ds:=by
  unfold chartDX chartDZ
  ring
theorem cauchy_plane (p x y:ℝ):|x+p*y|≤sqrt (1+p^2)*sqrt (x^2+y^2):=by
  have A:0≤sqrt (1+p^2)*sqrt (x^2+y^2):=by positivity
  apply (sq_le_sq₀ (abs_nonneg _) A).mp
  rw [sq_abs,mul_pow,sq_sqrt (by positivity :0≤1+p^2),sq_sqrt (by positivity :0≤x^2+y^2)]
  nlinarith [sq_nonneg (y-p*x)]
theorem horizontal_calibration {s t:ℝ}(sp:0<s)(ht:t∈Ioo (0:ℝ) 1)(ds dt:ℝ):
    t^3*|ds|≤sqrt ((chartDX s t ds dt)^2+(chartDZ s t ds dt)^2):=by
  have A:0<slope t:=slope_pos ht
  have B:slope t≤tail t+t*slope t:=by linarith [tail_calibration ht]
  have C:0≤tail t+t*slope t:=A.le.trans B
  have E:=cauchy_plane (slope t) (chartDX s t ds dt) (chartDZ s t ds dt)
  rw [chart_linear,abs_mul,abs_of_nonneg C] at E
  have R:=mul_le_mul_of_nonneg_right B (abs_nonneg ds)
  have D:slope t=t^3*sqrt (1+slope t^2):=by rw [slope_square_root ht];unfold slope;ring
  have C':0<sqrt (1+slope t^2):=by positivity
  apply (le_of_mul_le_mul_left ?_ C')
  rw [←mul_assoc,mul_comm (sqrt (1+slope t^2)) (t^3),←D]
  exact R.trans E
theorem pointwise_crosscut_bound {L s t:ℝ}(lp:0<L)(sp:0<s)(ht:t∈Ioo (0:ℝ) 1)(ds dt:ℝ):
    L^3/s^3*|ds|≤curveDensity L (chartZ s t) (chartDX s t ds dt) (chartDZ s t ds dt):=by
  unfold curveDensity chartZ
  calc _=(L^3/(s*t)^3)*(t^3*|ds|):=by field_simp [sp.ne',ht.1.ne'] <;>ring
       _≤_:=mul_le_mul_of_nonneg_left (horizontal_calibration sp ht ds dt) (div_nonneg (pow_nonneg lp.le _) (pow_nonneg (mul_pos sp ht.1).le _))
def crosscutDensity (L:ℝ)(S T DS DT:ℝ→ℝ)(q:ℝ):ℝ:=
  curveDensity L (chartZ (S q) (T q)) (chartDX (S q) (T q) (DS q) (DT q))
    (chartDZ (S q) (T q) (DS q) (DT q))
theorem true_crosscut_density {L:ℝ}{S T:ℝ→ℝ}{q:W}{ds dt:ℝ}(lp:0<L)(sp:0<S (q 0))
    (ht:T (q 0)∈Ioo (0:ℝ) 1)(H:HasDerivAt S ds (q 0))(J:HasDerivAt T dt (q 0)):
    density L (fun x=>chartX (S x) (T x)) (fun x=>chartZ (S x) (T x)) q=
      curveDensity L (chartZ (S (q 0)) (T (q 0))) (chartDX (S (q 0)) (T (q 0)) ds dt)
        (chartDZ (S (q 0)) (T (q 0)) ds dt):=by
  have ⟨A,B⟩:=chart_jet H J ht
  exact true_density lp (mul_pos sp ht.1) A B
theorem radial_primitive {L s ds a:ℝ}{S:ℝ→ℝ}(sp:0<s)(H:HasDerivAt S ds a)(e:S a=s):
    HasDerivAt (fun q=>-L^3/(2*(S q)^2)) (L^3/s^3*ds) a:=by
  have P:0<S a:=e.symm ▸ sp
  apply ((hasDerivAt_const a (-L^3)).fun_div ((H.pow 2).const_mul 2) (show 2*(S a)^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero _ P.ne'))).congr_deriv
  simp only [Pi.pow_apply]
  rw [e]
  field_simp [sp.ne'] <;>ring
theorem integrated_crosscut {L a b:ℝ}{S T DS DT:ℝ→ℝ}(lp:0<L)(ab:a≤b)
    (sp:∀q∈Icc a b,0<S q)(ht:∀q∈Icc a b,T q∈Ioo (0:ℝ) 1)
    (H:∀q∈Ioo a b,HasDerivAt S (DS q) q)
    (CS:ContinuousOn S (Icc a b))(CDS:ContinuousOn DS (Icc a b))
    (I:IntervalIntegrable (crosscutDensity L S T DS DT) volume a b):
    L^3/2*(1/(S a)^2-1/(S b)^2)≤∫q in a..b,crosscutDensity L S T DS DT q:=by
  let f:=fun q=> -L^3/(2*(S q)^2)
  have Fc:ContinuousOn f (Icc a b):=
    continuousOn_const.div ((CS.pow 2).const_mul 2) (fun q hq=>show 2*(S q)^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (sp q hq).ne'))
  have K:ContinuousOn (fun q=>L^3/(S q)^3*DS q) (Icc a b):=
    (continuousOn_const.div (CS.pow 3) (fun q hq=>pow_ne_zero _ (sp q hq).ne')).mul CDS
  have Ki:IntervalIntegrable (fun q=>L^3/(S q)^3*DS q) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    exact K
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab Fc
    (fun q hq=>radial_primitive (L:=L) (sp q ⟨hq.1.le,hq.2.le⟩) (H q hq) rfl) Ki
  have M:=intervalIntegral.integral_mono_on ab Ki I (fun q hq=>by
    calc _≤L^3/(S q)^3*|DS q|:=mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity [sp q hq])
         _≤_:=pointwise_crosscut_bound lp (sp q hq) (ht q hq) (DS q) (DT q))
  rw [F] at M
  unfold f at M
  convert M using 1 <;>ring
theorem centered_cut {L a b:ℝ}(lp:0<L)(ap:0<a)(ab:a≤b):
    (∫z in a..b,curveDensity L z 0 1)=L^3/2*(1/a^2-1/b^2):=by
  have I:IntervalIntegrable (fun z=>L^3/z^3) volume a b:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    exact continuousOn_const.div ((continuous_id.pow 3).continuousOn) (fun z hz=>show z^3≠0 from pow_ne_zero _ (ap.trans_le hz.1).ne')
  have C:ContinuousOn (fun z=>-L^3/(2*z^2)) (Icc a b):=
    continuousOn_const.div (((continuous_id.pow 2).continuousOn).const_mul 2) (fun z hz=>show 2*z^2≠0 from mul_ne_zero (by norm_num) (pow_ne_zero _ (ap.trans_le hz.1).ne'))
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab C
    (fun z hz=>by simpa using (radial_primitive (L:=L) (s:=z) (ap.trans hz.1) (hasDerivAt_id' z) rfl)) I
  unfold curveDensity
  simp only [zero_pow (by decide:2≠0),one_pow,zero_add,sqrt_one,mul_one]
  rw [E]
  ring
#print axioms horizontal_calibration
#print axioms true_crosscut_density
#print axioms integrated_crosscut
#print axioms centered_cut
end AdS5CFT4.Gauge.StripVacuum
