import AdS5CFT4.Perturbative.CuspSunsetRay

/-! Actual radial squared-momentum integral after the
equal-mass bubble, with squared masses (2,1,1). Its two
positive poles in the integrand are integrated using an
explicit log-ratio primitive and a true limit at infinity.
No UV-divergent pieces are evaluated separately. -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspSunset
open Real Set Filter MeasureTheory
open scoped Topology

def radial(t s:ℝ):ℝ:=1/((s+2)*((1+t)^2+t*s))
def radialPrimitive(t s:ℝ):ℝ:=(log (s+2)-log ((1+t)^2+t*s))/(1+t^2)

theorem radial_jet {t s:ℝ}(T:0<t)(S:0≤ s):
    HasDerivAt (radialPrimitive t) (radial t s) s:=by
  have A:0<s+2:=by positivity
  have B:0<(1+t)^2+t*s:=by positivity
  have H':HasDerivAt (fun x:ℝ=>(1+t)^2+t*x) t s:=by
    simpa using ((hasDerivAt_id s).const_mul t).const_add ((1+t)^2)
  have Y:=((hasDerivAt_id s).add_const 2).log A.ne'
  have Z:=H'.log B.ne'
  unfold radialPrimitive radial
  convert (Y.sub Z).div_const (1+t^2) using 1
  · rfl
  · simp only [id]
    field_simp [A.ne',B.ne',show 1+t^2≠0 by positivity]
    <;>ring

theorem ratio_top {t:ℝ}(T:0<t):
    Tendsto (fun s:ℝ=>(s+2)/((1+t)^2+t*s)) atTop (𝓝 (1/t)):=by
  have A:Tendsto (fun s:ℝ=>2/s) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have B:Tendsto (fun s:ℝ=>(1+t)^2/s) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have H:= (A.const_add 1).div (B.add_const t) (by simpa using T.ne')
  have V:Tendsto (fun s:ℝ=>(1+2/s)/((1+t)^2/s+t)) atTop (𝓝 (1/t)):=by
    convert H using 1 <;>first | rfl | simp
  apply V.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
  have A':0<(1+t)^2+t*s:=by positivity
  have B':0<(1+t)^2/s+t:=by positivity
  field_simp [S.ne',A'.ne',B'.ne']
  <;>ring

theorem primitive_top {t:ℝ}(T:0<t):
    Tendsto (radialPrimitive t) atTop (𝓝 (log (1/t)/(1+t^2))):=by
  have A:1/t≠0:=(div_pos zero_lt_one T).ne'
  have H:=((Real.continuousAt_log A).tendsto.comp (ratio_top T)).div_const (1+t^2)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s S
  unfold radialPrimitive
  rw [Function.comp_apply,Real.log_div (by positivity) (by positivity)]

theorem radial_actual {t:ℝ}(T:0<t):(∫s in Ioi (0:ℝ),radial t s)=sunsetRay t:=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s S=>radial_jet T S)
    (fun s S=>by have Z:0<s:=S;unfold radial;positivity) (primitive_top T)]
  unfold radialPrimitive sunsetRay weight
  simp only [zero_add,mul_zero,add_zero]
  have A:0<1+t:=by positivity
  rw [Real.log_div one_ne_zero T.ne',Real.log_one,zero_sub,
    Real.log_div (pow_ne_zero 2 A.ne') (by positivity),
    Real.log_mul (by norm_num) T.ne']
  ring

theorem radial_int {t:ℝ}(T:0<t):IntegrableOn (radial t) (Ioi 0):=
  integrableOn_Ioi_deriv_of_nonneg' (fun s S=>radial_jet T S)
    (fun s S=>by have Z:0<s:=S;unfold radial;positivity) (primitive_top T)

theorem ray_positive {t:ℝ}(T:0<t):0<sunsetRay t:=by
  unfold sunsetRay weight
  have H:1<(1+t)^2/(2*t):=(lt_div_iff₀ (by positivity)).2 (by nlinarith [sq_pos_of_pos T])
  exact mul_pos (log_pos H) (by positivity)

#print axioms radial_actual
#print axioms radial_int
end AdS5CFT4.Perturbative.CuspSunset
