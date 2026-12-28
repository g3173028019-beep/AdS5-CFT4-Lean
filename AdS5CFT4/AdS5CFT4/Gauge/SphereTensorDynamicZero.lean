import AdS5CFT4.Gauge.SphereTensorDynamicFixed
/-! The zero-frequency derivative is *the previously checked real
static profile* in the inverse radial frame z=H/r, not just some
independent zero-mode. The UV source and horizon response are
continuous in the frequency parameter of the integrated equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open Real Complex Set Filter MeasureTheory
open scoped Interval Topology
def zeroCandidate(a:ℝ)(h:8<a):CSpace where
  toFun z:=((-2*(z:ℝ)*liftDeriv a (sol a (by linarith)) (1-(z:ℝ)^2):ℝ):ℂ)
  continuous_toFun:=by
    apply Complex.continuous_ofReal.comp
    have D:=lift_cont (show 0<a by linarith) (sol a (show 2<a by linarith))
    exact (continuous_const.mul continuous_subtypeVal).mul (D.comp (continuous_const.sub (continuous_subtypeVal.pow 2)))
theorem zero_profile {a:ℝ}(h:8<a)(z:Seg):
    profile (zeroCandidate a h) z=(SphereTensor.profile a (by linarith) (1-(z:ℝ)^2):ℂ):=by
  let p:=fun t:ℝ=>(SphereTensor.profile a (show 2<a by linarith) (1-t^2):ℂ)
  have J:∀t∈uIcc (z:ℝ) 1,HasDerivAt p (zeroCandidate a h (clip t)) t:=by
    intro t ht
    rw [uIcc_of_le z.property.2] at ht
    have ht':t∈Icc (0:ℝ) 1:=⟨z.property.1.trans ht.1,ht.2⟩
    have K:HasDerivAt (fun t:ℝ=>1-t^2) (-2*t) t:=by convert (hasDerivAt_pow 2 t).const_sub 1 using 1 <;>ring
    have D:=((SphereTensor.profile_jet (show 2<a by linarith) (1-t^2)).comp t K).ofReal_comp
    apply D.congr_deriv
    change ((liftDeriv a (sol a (by linarith)) (1-t^2)*(-2*t):ℝ):ℂ)=_
    unfold zeroCandidate
    simp [clip,projIcc_of_mem zero_le_one ht']
    ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt J
    (((zeroCandidate a h).continuous.comp clipC).intervalIntegrable (z:ℝ) 1)
  have H:p 1=1:=by
    dsimp [p]
    rw [show (1:ℝ)-1^2=0 by norm_num,show SphereTensor.profile a (by linarith:2<a) 0=1 from (SphereTensor.profile_agrees (by linarith:2<a) zeroX).trans (sol_horizon (by linarith))]
    norm_num
  rw [H] at E
  unfold profile
  rw [E]
  simp [p]
lemma roundtrip(x:Seg):toX (fromX x)=x:=by
  apply Subtype.ext
  change 1-(sqrt (1-(x:ℝ)))^2=x
  rw [Real.sq_sqrt (sub_nonneg.mpr x.property.2)]
  ring
theorem zero_avg {a:ℝ}(h:8<a)(z:Seg):
    avg (zeroCandidate a h) z=(SphereTensor.avg (sol a (by linarith)) (toX z):ℂ):=by
  unfold avg SphereTensor.avg
  rw [←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [zero_profile h]
  change (SphereTensor.profile a (by linarith:2<a) (toX (sampleZ z t)):ℂ)=_
  rw [sampleZ,roundtrip,SphereTensor.profile_agrees]
theorem zero_fixed {a:ℝ}(h:8<a):dyn a (by linarith) 0 (zeroCandidate a h)=zeroCandidate a h:=by
  ext z
  change -(angCoef a z:ℂ)*avg (zeroCandidate a h) z+0*((freqNum z:ℂ)-AdS5CFT4.Gauge.ShearVolterra.integralOp (zeroCandidate a h) z)/(freqDen a z:ℂ)=_
  rw [zero_avg h]
  have C:clip (1-(z:ℝ)^2)=toX z:=projIcc_of_mem zero_le_one (toX z).property
  simp only [zero_mul,zero_div,add_zero]
  change _=((-2*(z:ℝ)*liftDeriv a (sol a (by linarith)) (1-(z:ℝ)^2):ℝ):ℂ)
  unfold angCoef liftDeriv
  rw [C,derivOp]
  unfold coef den
  change _=((-2*(z:ℝ)*(2/(a+(1-(toX z:ℝ))*(a+1))*SphereTensor.avg (sol a (by linarith)) (toX z)):ℝ):ℂ)
  rw [←Complex.ofReal_neg,←Complex.ofReal_mul]
  apply congrArg (fun u:ℝ=>(u:ℂ))
  have E:(toX z:ℝ)=1-(z:ℝ)^2:=rfl
  rw [E]
  ring_nf

theorem actual_zero {a:ℝ}(h:8<a)(z:Seg):
    profile (slope a h 0) z=(SphereTensor.profile a (by linarith) (1-(z:ℝ)^2):ℂ):=by
  rw [←slope_unique h (by norm_num:‖(0:ℂ)‖<1) (zero_fixed h)]
  exact zero_profile h z
def uv(a:ℝ)(h:8<a)(lam:ℂ):ℂ:=profile (slope a h lam) 0
theorem uv_cont_zero {a:ℝ}(h:8<a):
    Tendsto (uv a h) (𝓝 0) (𝓝 ((sol a (by linarith) oneX:ℝ):ℂ)):=by
  have Z:uv a h 0=(sol a (by linarith) oneX:ℂ):=by
    unfold uv
    change profile (slope a h 0) (zeroX:ℝ)=_
    rw [actual_zero h zeroX]
    change ((SphereTensor.profile a (by linarith:2<a) (1-0^2):ℝ):ℂ) = _
    norm_num [profile_UV]
  rw [←Z]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have E:∀ᶠ lam:ℂ in 𝓝 0,‖uv a h lam-uv a h 0‖≤4*‖lam‖*(3+2*‖slope a h 0‖)/a:=by
    have H:∀ᶠ lam:ℂ in 𝓝 0,‖lam‖<1:=by
      have C:=continuous_norm.continuousAt (x:=(0:ℂ)).tendsto
      exact C.eventually_lt_const (by norm_num)
    filter_upwards [H] with lam hl
    exact (profile_diff_bound (slope a h lam) (slope a h 0) zeroX).trans (slope_at_zero h hl)
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) E
  have T: Tendsto (fun lam:ℂ=>‖lam‖) (𝓝 0) (𝓝 0):=by simpa using continuous_norm.continuousAt (x:=(0:ℂ)).tendsto
  simpa using ((T.const_mul 4).mul_const (3+2*‖slope a h 0‖)).div_const a
#print axioms actual_zero
#print axioms uv_cont_zero
end AdS5CFT4.Gauge.SphereTensor.Dynamic
