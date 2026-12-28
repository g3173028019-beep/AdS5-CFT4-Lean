import AdS5CFT4.Gauge.TensorMomentumFixedGlobal
import AdS5CFT4.Gauge.ShearComplexHorizon
/-! Actual finite-k horizon limits of arbitrary fixed-band glued data. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open Complex Real Set Filter RealFrequency
open AdS5CFT4.Gauge.BulkSound (ext_cont)
open scoped Topology
theorem kFixedEnv_horizon {k:ℝ} {Q:ℂ} (J:KFixedJost k Q):
    Tendsto (fun s=>kFixedEnv J ((s-J.band.a)/width J.band)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have N:Tendsto (kFixedEnv J) (𝓝 (1:ℝ)) (𝓝 1):=by
    unfold kFixedEnv
    have L:=J.law 1 (by norm_num)
    have Z:scatterC Q J.band (weightMap k J.band*J.U) 1=0:=by unfold scatterC growTailC;simp [tail_end]
    rw [Z,add_zero] at L
    simpa only [L] using ((ext_cont J.U).continuousAt (x:=(1:ℝ))).tendsto
  exact N.comp (Euclidean.coord_horizon _)
theorem kFixedPrime_horizon {k:ℝ} {Q:ℂ} (J:KFixedJost k Q):
    Tendsto (fun s=>kFixedPrime J ((s-J.band.a)/width J.band)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have N:=((growTailC_cont J.pos J.band (weightMap k J.band*J.U)) 1 (by norm_num)).tendsto.neg
  change Tendsto (kFixedPrime J) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 (-(growTailC Q J.band (weightMap k J.band*J.U) 1))) at N
  simp only [growTailC,tail_end,mul_zero,neg_zero] at N
  exact N.comp (Euclidean.coord_horizon_within _)
theorem kFixedScaled_horizon {k:ℝ} {Q:ℂ} {J:KFixedJost k Q} (M:KFixedMatch k Q J):
    Tendsto (fun s=>Complex.exp (Q*(T s:ℂ))*(kFixedGlobal M s).1) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  let B:=J.band
  let q:=fun s:ℝ=>(s-B.a)/width B
  have C:Continuous (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)):=Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)
  have A:Tendsto (fun s:ℝ=>((s*Real.sqrt s:ℝ):ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using (C.continuousAt (x:=(1:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have K:=A.mul (kFixedEnv_horizon J);simp only [mul_one] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
  have r:=horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)
  unfold kFixedGlobal;rw [if_neg a.not_ge]
  unfold kFixedHorChart kFixedHorPair fromOptical kFixedWave
  change (↑(s*Real.sqrt s):ℂ)*kFixedEnv J (q s)=Complex.exp (Q*(T s:ℂ))*(↑(scale B (q s))*(halfDC Q B (q s)*kFixedEnv J (q s)))
  have E':Complex.exp (Q*(T s:ℂ))*halfDC Q B (q s)=1:=by
    unfold halfDC q;rw [r,←Complex.exp_add];simp
  rw [show scale B (q s)=s*Real.sqrt s by unfold scale q;rw [r]]
  linear_combination -(↑(s*Real.sqrt s):ℂ)*kFixedEnv J (q s)*E'
theorem kFixedOptical_decay {k:ℝ} {Q:ℂ} (J:KFixedJost k Q):
    Tendsto (fun s=>kFixedWave J ((s-J.band.a)/width J.band)) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>kFixedMomentum J ((s-J.band.a)/width J.band)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=J.band
  let q:=fun s:ℝ=>(s-B.a)/width B
  have D:=halfC_decay J.pos
  have E:Tendsto (fun s=>halfDC Q B (q s)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s p a
    unfold halfDC q;rw [horCoord_rad (show s∈Ico B.a 1 from ⟨a.le,p⟩)]
  constructor
  · simpa only [kFixedWave,zero_mul] using E.mul (kFixedEnv_horizon J)
  · simpa only [kFixedMomentum,zero_mul] using E.mul (((kFixedEnv_horizon J).const_mul (-Q)).add (kFixedPrime_horizon J))
theorem kFixedHorizon_decay {k:ℝ} {Q:ℂ} {J:KFixedJost k Q} (M:KFixedMatch k Q J):
    Tendsto (fun s=>(kFixedGlobal M s).1) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    Tendsto (fun s=>(kFixedGlobal M s).2) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  let B:=J.band
  let q:=fun s:ℝ=>(s-B.a)/width B
  obtain ⟨W,P⟩:=kFixedOptical_decay J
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
    unfold kFixedGlobal;rw [if_neg a.not_ge];rfl
  · apply J.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds B.ahi)] with s a
    unfold kFixedGlobal;rw [if_neg a.not_ge];rfl
#print axioms kFixedScaled_horizon
#print axioms kFixedHorizon_decay
end AdS5CFT4.Gauge.TensorMomentum
