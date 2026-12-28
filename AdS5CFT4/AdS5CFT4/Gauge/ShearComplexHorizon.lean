import AdS5CFT4.Gauge.ShearComplexGlobal
import AdS5CFT4.Gauge.ShearEuclHorizon
/-! True Euclidean horizon decay: the optical radius diverges and the
real radial momentum and field both decay exponentially, while the
coefficient of the regular decaying mode is exactly one. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
theorem halfC_decay {Q:ℂ} (h:0<Q.re):
    Tendsto (fun s=>Complex.exp (-Q*(T s:ℂ))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply (Euclidean.half_decay h).congr
  intro s;rw [Complex.norm_exp];congr 1;simp [Complex.mul_re]
theorem envC_horizon {Q:ℂ} (h:0<Q.re):
    Tendsto (fun s=>envlC Q h ((s-(cBand Q h).a)/width (cBand Q h))) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have N:Tendsto (envlC Q h) (𝓝 (1:ℝ)) (𝓝 1):=by
    unfold envlC
    simpa only [ingoingC_horizon] using ((ext_cont (ingoingC Q h)).continuousAt (x:=(1:ℝ))).tendsto
  exact N.comp (Euclidean.coord_horizon _)
theorem envPrimeC_horizon {Q:ℂ} (h:0<Q.re):
    Tendsto (fun s=>envPrimeC Q h ((s-(cBand Q h).a)/width (cBand Q h))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have N:=((growTailC_cont h (cBand Q h) (ingoingC Q h)) 1 (by norm_num)).tendsto.neg
  change Tendsto (envPrimeC Q h) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (-(growTailC Q (cBand Q h) (ingoingC Q h) 1))) at N
  simp only [growTailC,tail_end,mul_zero,neg_zero] at N
  exact N.comp (Euclidean.coord_horizon_within _)
theorem scaled_complex_horizon {Q:ℂ} (h:0<Q.re) (M:ComplexMatching Q h):
    Tendsto (fun s=>Complex.exp (Q*(T s:ℂ))*(globalFieldC M s).1) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  let B:=cBand Q h
  let q:=fun s:ℝ=>(s-B.a)/width B
  have C:Continuous (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)):=Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)
  have A:Tendsto (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have K:=A.mul (envC_horizon h);simp only [mul_one] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
  have r:=horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)
  unfold globalFieldC;rw [if_neg a.not_ge]
  unfold horChartC horPairC tensorC waveC
  change (↑(s*Real.sqrt s):ℂ)*envlC Q h (q s)=Complex.exp (Q*(T s:ℂ))*(↑(scale B (q s))*(halfDC Q B (q s)*envlC Q h (q s)))
  have E':Complex.exp (Q*(T s:ℂ))*halfDC Q B (q s)=1:=by
    unfold halfDC q;rw [r,←Complex.exp_add];simp
  rw [show scale B (q s)=s*Real.sqrt s by unfold scale q;rw [r]]
  linear_combination -(↑(s*Real.sqrt s):ℂ)*envlC Q h (q s)*E'
theorem horizonC_optical_decay {Q:ℂ} (h:0<Q.re):
    Tendsto (fun s=>waveC Q h ((s-(cBand Q h).a)/width (cBand Q h))) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>momentumC Q h ((s-(cBand Q h).a)/width (cBand Q h))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=cBand Q h
  let q:=fun s:ℝ=>(s-B.a)/width B
  have D:=halfC_decay h
  have E:Tendsto (fun s=>halfDC Q B (q s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
    unfold halfDC q;rw [horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)]
  constructor
  · simpa only [waveC,zero_mul] using E.mul (envC_horizon h)
  · simpa only [momentumC,zero_mul] using E.mul (((envC_horizon h).const_mul (-Q)).add (envPrimeC_horizon h))
theorem horizonC_decay {Q:ℂ} (h:0<Q.re) (M:ComplexMatching Q h):
    Tendsto (fun s=>(globalFieldC M s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>(globalFieldC M s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=cBand Q h
  let q:=fun s:ℝ=>(s-B.a)/width B
  obtain ⟨W,P⟩:=horizonC_optical_decay h
  have R:=rad_cont B
  have S:Continuous (scale B):=R.mul (Real.continuous_sqrt.comp R)
  have I':Continuous (invScale B):=continuous_const.div S (fun t=>(scale_pos B t).ne')
  have M':Continuous (mix B):=continuous_const.mul (((continuous_const.sub (R.pow 4)).mul (Real.continuous_sqrt.comp R)).div (R.pow 3) (fun t=>pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne'))
  have A:=((Complex.continuous_ofReal.comp S).continuousAt (x:=(1:ℝ))).tendsto.comp (Euclidean.coord_horizon B)
  have I0:=((Complex.continuous_ofReal.comp I').continuousAt (x:=(1:ℝ))).tendsto.comp (Euclidean.coord_horizon B)
  have M0:=((Complex.continuous_ofReal.comp M').continuousAt (x:=(1:ℝ))).tendsto.comp (Euclidean.coord_horizon B)
  have F:=A.mul W;have J:=(I0.mul P).add (M0.mul W)
  simp only [mul_zero,add_zero] at F J
  constructor
  · apply F.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s a
    unfold globalFieldC;rw [if_neg a.not_ge];rfl
  · apply J.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s a
    unfold globalFieldC;rw [if_neg a.not_ge];rfl
#print axioms scaled_complex_horizon
#print axioms horizonC_decay
end AdS5CFT4.Gauge.ShearSpectral.ComplexDamped

