import AdS5CFT4.Gauge.ThermalBallTrial
/-! Actual pointwise quadratic area limit from the rationalized
trial, using a real derivative limit of the exponential. No exchange
of limit and integral occurs here; uniform integrable domination
is proved in the following leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalBall
open Real Set Filter
open scoped Topology
def middle0 (t:ℝ):ℝ:=2*t*shapeD t+4*shape t+t^4
def quad0 (t:ℝ):ℝ:=(1-t^2)*((shapeD t)^2+t^4*middle0 t)
def residual0 (t:ℝ):ℝ:=quad0 t/2-(linCoeff t)^2/8
def density0 (t:ℝ):ℝ:=angularWeight t*residual0 t
theorem Fexp_jet (t:ℝ):HasDerivAt (fun m=>Fexp m t) (4*shape t) 0:=by
  unfold Fexp
  apply ((((hasDerivAt_id' (0:ℝ)).const_mul 4).mul_const (shape t)).exp).congr_deriv
  simp
theorem exp_divided_limit (t:ℝ):
    Tendsto (fun m:ℝ=>(Fexp m t-1)/m) (𝓝[>] (0:ℝ)) (𝓝 (4*shape t)):=by
  have E: Fexp 0 t=1:=by simp [Fexp]
  simpa only [zero_add,E,smul_eq_mul,div_eq_mul_inv,mul_comm] using (Fexp_jet t).tendsto_slope_zero_right
theorem middle_limit (t:ℝ):
    Tendsto (fun m:ℝ=>middleCoeff m t) (𝓝[>] (0:ℝ)) (𝓝 (middle0 t)):=by
  have M:Tendsto (fun m:ℝ=>m) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have E:Tendsto (fun m:ℝ=>Fexp m t) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [Fexp] using (Fexp_jet t).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have A:Tendsto (fun m:ℝ=>2*t*shapeD t+m*t^2*(shapeD t)^2) (𝓝[>] (0:ℝ)) (𝓝 (2*t*shapeD t)):=by
    simpa using ((M.mul_const (t^2)).mul_const ((shapeD t)^2)).const_add (2*t*shapeD t)
  have N:=((A.mul E).add (exp_divided_limit t)).add (E.const_mul (t^4))
  have D:Tendsto (fun m:ℝ=>1-m*t^4*Fexp m t) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((M.mul_const (t^4)).mul E)
  unfold middleCoeff middle0
  simpa only [mul_one,div_one,Pi.div_def] using N.div D one_ne_zero
theorem quadraticInside_limit (t:ℝ):
    Tendsto (fun m:ℝ=>quadraticInside m t) (𝓝[>] (0:ℝ)) (𝓝 (quad0 t)):=by
  unfold quadraticInside quad0
  exact (((middle_limit t).const_mul (t^4)).const_add ((shapeD t)^2)).const_mul (1-t^2)
theorem trialG_limit {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    Tendsto (fun m:ℝ=>trialG m t) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)):=by
  have M:Tendsto (fun m:ℝ=>m) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have T:Tendsto (fun m:ℝ=>1+m*linCoeff t+m^2*quadraticInside m t) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)):=by
    simpa using ((M.mul_const (linCoeff t)).const_add 1).add ((M.pow 2).mul (quadraticInside_limit t))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1/2))] with m hm mh
  exact (exact_trialG hm mh.le ht).symm
theorem second_density_point {t:ℝ} (ht:t∈Ioo (0:ℝ) 1):
    Tendsto (fun m:ℝ=>trialSecond m t) (𝓝[>] (0:ℝ)) (𝓝 (density0 t)):=by
  have M:Tendsto (fun m:ℝ=>m) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have S:Tendsto (fun m:ℝ=>sqrt (trialG m t)+1) (𝓝[>] (0:ℝ)) (𝓝 (2:ℝ)):=by
    have H:=(trialG_limit ht).sqrt.add_const 1
    norm_num at H
    exact H
  have B:=quadraticInside_limit t
  have A:Tendsto (fun m:ℝ=>linCoeff t*(linCoeff t+m*quadraticInside m t)) (𝓝[>] (0:ℝ)) (𝓝 ((linCoeff t)^2)):=by
    simpa only [zero_mul,add_zero,pow_two] using (((M.mul B).const_add (linCoeff t)).const_mul (linCoeff t))
  have E: Tendsto (fun m:ℝ=>linCoeff t*(linCoeff t+m*quadraticInside m t)/(2*(sqrt (trialG m t)+1)^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((linCoeff t)^2/8)):=by
    convert A.div ((S.pow 2).const_mul 2) (by norm_num) using 1 <;>norm_num
  have V: Tendsto (fun m:ℝ=>residual2 m t) (𝓝[>] (0:ℝ)) (𝓝 (residual0 t)):=
    (B.div S (by norm_num)).sub E
  exact V.const_mul (angularWeight t)
#print axioms exp_divided_limit
#print axioms second_density_point
end AdS5CFT4.Gauge.ThermalBall
