import AdS5CFT4.Moduli.D3WarpedBIonF1
/-! Actual characteristic coefficient of the derived scalar
worldsheet quadratic principal part. The source-reaching end has
infinite optical length already in this fixed-background classical
spectator sector. No spectral completeness or quantum gap claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.WarpedSpectator
open Real MeasureTheory Set Filter
open scoped Topology Interval

def opticalZ(Q Xinf C z:ℝ):ℝ:=sqrt (H C z+Q^2/(Xinf-z)^4)
def opticalR(Q Xinf C r:ℝ):ℝ:=sqrt (1+H C (depth Q Xinf r)*(slope Q r)^2)

theorem actual_characteristic_bound(Q Xinf C z dt dz:ℝ)(cp:0<C)
    (causal:-dt^2+(H C z+Q^2/(Xinf-z)^4)*dz^2≤0):
    opticalZ Q Xinf C z*|dz|≤|dt|:=by
  have P:0≤opticalZ Q Xinf C z:=sqrt_nonneg _
  have D0:0≤H C z+Q^2/(Xinf-z)^4:=by unfold H;positivity
  apply (sq_le_sq₀ (mul_nonneg P (abs_nonneg _)) (abs_nonneg _)).mp
  rw [mul_pow,opticalZ,sq_sqrt D0,sq_abs,sq_abs]
  linarith

theorem radial_optical_transform {Q Xinf r:ℝ}(qp:0<Q)(rp:0<r)(C:ℝ)
    (cp:0<C):
    opticalR Q Xinf C r=slope Q r*opticalZ Q Xinf C (depth Q Xinf r):=by
  have S:0<slope Q r:=by unfold slope;positivity
  have P:0≤H C (depth Q Xinf r)+Q^2/(Xinf-depth Q Xinf r)^4:=by
    unfold H;positivity
  have R:0≤1+H C (depth Q Xinf r)*(slope Q r)^2:=by unfold H;positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg S.le (sqrt_nonneg _))).mp
  rw [sq_sqrt R,mul_pow,sq_sqrt P]
  unfold slope depth spike
  rw [show Xinf-(Xinf-Q/r)=Q/r by ring]
  field_simp [qp.ne',rp.ne']
  <;>ring

theorem actual_optical_lower(Q Xinf:ℝ){C z:ℝ}(cp:0<C)(zp:0<z):
    sqrt C/z^2≤opticalZ Q Xinf C z:=by
  have P:0≤H C z+Q^2/(Xinf-z)^4:=by unfold H;positivity
  apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [sq_sqrt P,div_pow,sq_sqrt cp.le]
  unfold H
  rw [←pow_mul]
  norm_num
  linarith [show 0≤Q^2/(Xinf-z)^4 by positivity]

theorem actual_scaled_depth_optical {C Xinf:ℝ}(cp:0<C)(xp:0<Xinf)(Q:ℝ):
    Tendsto (fun z=>z^2*opticalZ Q Xinf C z) (𝓝[>] 0) (𝓝 (sqrt C)):=by
  let G:=fun z:ℝ=>sqrt (z^4+C+Q^2*z^4/(Xinf-z)^4)
  have A:Continuous (fun z:ℝ=>Q^2*z^4):=by fun_prop
  have B:Continuous (fun z:ℝ=>(Xinf-z)^4):=by fun_prop
  have Cc:Continuous (fun z:ℝ=>z^4+C):=by fun_prop
  have gc:ContinuousAt G 0:=(Cc.continuousAt.add
    (A.continuousAt.div B.continuousAt (by norm_num;positivity))).sqrt
  have E:G 0=sqrt C:=by unfold G;norm_num
  rw [←E]
  apply gc.continuousWithinAt.tendsto.congr'
  have NN:∀ᶠ z in 𝓝[>] (0:ℝ),z<Xinf:=nhdsWithin_le_nhds (gt_mem_nhds xp)
  filter_upwards [NN,self_mem_nhdsWithin] with z hz zp
  have Z:0<z:=zp
  have h0:0≤H C z+Q^2/(Xinf-z)^4:=by unfold H;positivity
  have h1:0≤z^4+C+Q^2*z^4/(Xinf-z)^4:=by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))).mp
  rw [sq_sqrt h1,mul_pow,sq_sqrt h0]
  unfold H
  field_simp [Z.ne',(sub_pos.mpr hz).ne']
  <;>ring

theorem world_optical_cont(Q C:ℝ){Xinf lo hi:ℝ}(lp:0<lo)(hh:hi<Xinf):
    ContinuousOn (opticalZ Q Xinf C) (Icc lo hi):=by
  have D:∀z∈Icc lo hi,z^4≠0:=fun z hz=>pow_ne_zero 4 (lp.trans_le hz.1).ne'
  have E:∀z∈Icc lo hi,(Xinf-z)^4≠0:=
    fun z hz=>pow_ne_zero 4 (sub_pos.mpr (hz.2.trans_lt hh)).ne'
  unfold opticalZ H
  exact (((continuousOn_const.add (continuousOn_const.div (continuous_id.pow 4).continuousOn D)).add
    (continuousOn_const.div ((continuous_const.sub continuous_id).pow 4).continuousOn E))).sqrt

theorem actual_optical_integral_bound(Q:ℝ){C Xinf lo hi:ℝ}(cp:0<C)(lp:0<lo)(lh:lo≤hi)(hh:hi<Xinf):
    sqrt C*(lo⁻¹-hi⁻¹)≤∫z in lo..hi,opticalZ Q Xinf C z:=by
  have KD:∀z∈Icc lo hi,z^2≠0:=fun z hz=>pow_ne_zero _ (lp.trans_le hz.1).ne'
  have K:ContinuousOn (fun z:ℝ=>sqrt C/z^2) (Icc lo hi):=
    continuousOn_const.div (continuous_id.pow 2).continuousOn KD
  have F:ContinuousOn (fun z:ℝ=> -sqrt C/z) (Icc lo hi):=
    continuousOn_const.div continuousOn_id (fun z hz=>(lp.trans_le hz.1).ne')
  have J:∀z∈Ioo lo hi,HasDerivAt (fun z:ℝ=> -sqrt C/z) (sqrt C/z^2) z:=by
    intro z hz
    apply ((hasDerivAt_const z (-sqrt C)).div (hasDerivAt_id' z) (lp.trans hz.1).ne').congr_deriv
    ring
  have K1:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le lh F J (K.intervalIntegrable_of_Icc lh)
  have E:(-sqrt C/hi)-(-sqrt C/lo)=sqrt C*(lo⁻¹-hi⁻¹):=by ring
  rw [←E,←K1]
  apply intervalIntegral.integral_mono_on lh (K.intervalIntegrable_of_Icc lh)
    ((world_optical_cont Q C lp hh).intervalIntegrable_of_Icc lh)
  intro z hz
  exact actual_optical_lower Q Xinf cp (lp.trans_le hz.1)

theorem actual_infinite_optical_depth(Q:ℝ){C Xinf hi:ℝ}(cp:0<C)(hp:0<hi)(hh:hi<Xinf):
    Tendsto (fun lo=>∫z in lo..hi,opticalZ Q Xinf C z) (𝓝[>] 0) atTop:=by
  have A0:Tendsto (fun lo:ℝ=>lo⁻¹-hi⁻¹) (𝓝[>] 0) atTop:=by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right _ (-hi⁻¹) tendsto_inv_nhdsGT_zero)
  have A:=A0.const_mul_atTop (sqrt_pos.mpr cp)
  apply tendsto_atTop_mono' _ ?_ A
  have NN:∀ᶠ lo in 𝓝[>] (0:ℝ),lo<hi:=nhdsWithin_le_nhds (gt_mem_nhds hp)
  filter_upwards [NN,self_mem_nhdsWithin] with lo hl lp
  exact actual_optical_integral_bound Q cp lp hl.le hh

#print axioms actual_characteristic_bound
#print axioms radial_optical_transform
#print axioms actual_scaled_depth_optical
#print axioms actual_optical_integral_bound
#print axioms actual_infinite_optical_depth
end AdS5CFT4.Moduli.D3BIon.WarpedSpectator
