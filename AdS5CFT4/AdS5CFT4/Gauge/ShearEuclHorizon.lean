import AdS5CFT4.Gauge.ShearEuclGlobal
/-! True Euclidean horizon decay: the optical radius diverges and the
real radial momentum and field both decay exponentially, while the
coefficient of the regular decaying mode is exactly one. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Euclidean
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
theorem T_horizon : Tendsto T (𝓝[<] (1:ℝ)) atTop:=by
  apply tendsto_atTop.mpr
  intro R
  obtain ⟨s,S,E⟩:=exterior_covers (show 0<max R 1 by exact lt_of_lt_of_le zero_lt_one (le_max_right ..))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds S.2)] with t ht hs
  exact (le_max_left R 1).trans (E ▸ (T_strict.monotoneOn S ⟨S.1.trans hs,ht⟩ hs.le))
theorem half_decay {Q:ℝ} (h:0<Q):Tendsto (fun s=>Real.exp (-Q*T s)) (𝓝[<] (1:ℝ)) (𝓝 0):=
  Real.tendsto_exp_atBot.comp (T_horizon.const_mul_atTop_of_neg (neg_lt_zero.mpr h))
theorem coord_horizon (B:Band):Tendsto (fun s:ℝ=>(s-B.a)/width B) (𝓝[<] (1:ℝ)) (𝓝 (1:ℝ)):=by
  have C:Continuous (fun s:ℝ=>(s-B.a)/width B):=(continuous_id.sub continuous_const).div_const _
  have e:(1-B.a)/width B=1:=div_self (width_pos B).ne'
  simpa only [e] using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
theorem coord_horizon_within (B:Band):Tendsto (fun s:ℝ=>(s-B.a)/width B) (𝓝[<] (1:ℝ)) (𝓝[Icc (0:ℝ) 1] (1:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr;refine ⟨coord_horizon B,?_⟩
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s hs ha
  exact Ico_subset_Icc_self (horCoord (show s∈Ico B.a 1 from ⟨ha.le,hs⟩))
theorem env_horizon {Q:ℝ} (h:0<Q):
    Tendsto (fun s=>envlE Q h ((s-(narrow Q h).a)/width (narrow Q h))) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have N:Tendsto (envlE Q h) (𝓝 (1:ℝ)) (𝓝 1):=by
    unfold envlE
    simpa only [ingoingE_horizon] using ((ext_cont (ingoingE Q h)).continuousAt (x:=(1:ℝ))).tendsto
  exact N.comp (coord_horizon _)
theorem envPrime_horizon {Q:ℝ} (h:0<Q):
    Tendsto (fun s=>envPrimeE Q h ((s-(narrow Q h).a)/width (narrow Q h))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have N:=((growTail_cont h (narrow Q h) (ingoingE Q h)) 1 (by norm_num)).tendsto.neg
  change Tendsto (envPrimeE Q h) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (-(growTail Q (narrow Q h) (ingoingE Q h) 1))) at N
  simp only [growTail,tail_end,mul_zero,neg_zero] at N
  exact N.comp (coord_horizon_within _)
theorem scaled_horizon_field {Q:ℝ} (h:0<Q) (M:EuclMatching Q h):
    Tendsto (fun s=>(Real.exp (Q*T s):ℂ)*(globalFieldE M s).1) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  let B:=narrow Q h
  let q:=fun s:ℝ=>(s-B.a)/width B
  have C:Continuous (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)):=Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)
  have A:Tendsto (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have K:=A.mul (env_horizon h);simp only [mul_one] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
  have r:=horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)
  unfold globalFieldE;rw [if_neg a.not_ge]
  unfold horChartE horPairE tensorE waveE
  change (↑(s*Real.sqrt s):ℂ)*envlE Q h (q s)=(Real.exp (Q*T s):ℂ)*(↑(scale B (q s))*((halfD Q B (q s):ℂ)*envlE Q h (q s)))
  have E:Real.exp (Q*T s)*halfD Q B (q s)=1:=by
    unfold halfD q;rw [r,←Real.exp_add];simp
  have E':(Real.exp (Q*T s):ℂ)*(halfD Q B (q s):ℂ)=1:=by exact_mod_cast E
  rw [show scale B (q s)=s*Real.sqrt s by unfold scale q;rw [r]]
  linear_combination -(↑(s*Real.sqrt s):ℂ)*envlE Q h (q s)*E'
theorem horizon_optical_decay {Q:ℝ} (h:0<Q):
    Tendsto (fun s=>waveE Q h ((s-(narrow Q h).a)/width (narrow Q h))) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>momentumE Q h ((s-(narrow Q h).a)/width (narrow Q h))) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=narrow Q h
  let q:=fun s:ℝ=>(s-B.a)/width B
  have D:Tendsto (fun s=>(Real.exp (-Q*T s):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have C:Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝 0) (𝓝 0):=by simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto
    exact C.comp (half_decay h)
  have E:Tendsto (fun s=>(halfD Q B (q s):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
    unfold halfD q;rw [horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)]
  constructor
  · simpa only [waveE,zero_mul] using E.mul (env_horizon h)
  · simpa only [momentumE,zero_mul] using E.mul (((env_horizon h).const_mul (-(Q:ℂ))).add (envPrime_horizon h))
theorem horizon_decay {Q:ℝ} (h:0<Q) (M:EuclMatching Q h):
    Tendsto (fun s=>(globalFieldE M s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>(globalFieldE M s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=narrow Q h
  let q:=fun s:ℝ=>(s-B.a)/width B
  obtain ⟨W,P⟩:=horizon_optical_decay h
  have R:=rad_cont B
  have S:Continuous (scale B):=R.mul (Real.continuous_sqrt.comp R)
  have I':Continuous (invScale B):=continuous_const.div S (fun t=>(scale_pos B t).ne')
  have M':Continuous (mix B):=continuous_const.mul (((continuous_const.sub (R.pow 4)).mul (Real.continuous_sqrt.comp R)).div (R.pow 3) (fun t=>pow_ne_zero 3 (lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) (rad_mem B t).1).ne'))
  have A:=((Complex.continuous_ofReal.comp S).continuousAt (x:=(1:ℝ))).tendsto.comp (coord_horizon B)
  have I0:=((Complex.continuous_ofReal.comp I').continuousAt (x:=(1:ℝ))).tendsto.comp (coord_horizon B)
  have M0:=((Complex.continuous_ofReal.comp M').continuousAt (x:=(1:ℝ))).tendsto.comp (coord_horizon B)
  have F:=A.mul W;have J:=(I0.mul P).add (M0.mul W)
  simp only [mul_zero,add_zero] at F J
  constructor
  · apply F.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s a
    unfold globalFieldE;rw [if_neg a.not_ge];rfl
  · apply J.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s a
    unfold globalFieldE;rw [if_neg a.not_ge];rfl
#print axioms scaled_horizon_field
#print axioms horizon_decay
end AdS5CFT4.Gauge.ShearSpectral.Euclidean

