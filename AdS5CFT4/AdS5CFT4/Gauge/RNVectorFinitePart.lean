import AdS5CFT4.Gauge.RNVectorUVSubtraction

/-! # Boundary logarithmic subtraction of the charged retarded current
For arbitrary small complex λ the sole divergent canonical term is
λ²·A_source log x. Its remaining UV coefficient is measured on the actual
radial solution. The finite part depends on the subtraction scale at O(λ²);
the pole residue below does not. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector.Hot
open Complex Set Filter MeasureTheory
open BulkSound (extn ext_cont)
open scoped Topology
def finiteZ (p:Params) (l:ℂ) (x:ℝ):=(U p 1:ℂ)^2+∫t in x..1,rem p l t
def finiteK (p:Params) (l:ℂ):= -2*(beta p:ℂ)*source p l-l*finiteZ p l 0
def subK (p:Params) (l:ℂ) (x:ℝ):=K p l x-l^2*source p l*(Real.log x:ℂ)
theorem y0 (p:Params) (l:ℂ):Y p l 0=source p l:=by
  have a:=valueA p l VectorShear.zero
  change (U p 0:ℂ)*Y p l 0=source p l at a;simpa [U] using a
theorem split_Z (p:Params) {l:ℂ} (hg:good p l) {x:ℝ} (px:0<x) (x1:x≤1):
    Z p l x=finiteZ p l x-l*source p l*(Real.log x:ℂ):=by
  let c:=extn (slope p l) 0
  let iv:=fun t:ℝ=>((t⁻¹:ℝ):ℂ)
  have m:IntervalIntegrable iv volume x 1:=by
    apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le x1] at ht
    exact continuous_ofReal.continuousAt.comp (continuousAt_inv₀ (px.trans_le ht.1).ne') |>.continuousWithinAt
  have gm:IntervalIntegrable (g p l) volume x 1:=by
    apply ContinuousOn.intervalIntegrable;intro t ht;rw [uIcc_of_le x1] at ht
    exact ((ext_cont _).continuousAt.div continuous_ofReal.continuousAt (ofReal_ne_zero.mpr (px.trans_le ht.1).ne')).continuousWithinAt
  have eq:rem p l=(fun t:ℝ=>g p l t-c*iv t):=by funext t;unfold rem g c iv;push_cast;ring
  have il:(∫t in x..1,iv t)= -(Real.log x:ℂ):=by unfold iv;rw [intervalIntegral.integral_ofReal,integral_inv_of_pos px zero_lt_one,one_div,Real.log_inv,ofReal_neg]
  have v:c=l*source p l:=(slope_UV p hg).trans (congrArg (fun z=>l*z) (y0 p l))
  unfold Z finiteZ;rw [eq,intervalIntegral.integral_sub gm (m.const_mul c),intervalIntegral.integral_const_mul,il,v];ring

theorem finiteZ_at_UV (p:Params) {l:ℂ} (hg:good p l) (hl:‖l‖≤1) (hs:‖slope p l‖≤1):
    Tendsto (finiteZ p l) (𝓝[>] 0) (𝓝 (finiteZ p l 0)):=by
  have int:=remainder_int p hg hl hs
  have C:=intervalIntegral.continuousOn_primitive_interval' int (show (1:ℝ)∈uIcc 0 1 from right_mem_uIcc)
  have h:ContinuousOn (finiteZ p l) (uIcc 0 1):=by
    apply continuousOn_const.add
    change ContinuousOn (fun x:ℝ=>∫t in x..1,rem p l t) (uIcc 0 1)
    have sym:(fun x:ℝ=>∫t in x..1,rem p l t)=(fun x:ℝ=> -(∫t in (1:ℝ)..x,rem p l t)):=by funext x;exact intervalIntegral.integral_symm (f:=rem p l) (μ:=volume) 1 x
    rw [sym];exact C.neg
  have c:=h 0 left_mem_uIcc
  have e:𝓝[>] (0:ℝ) ≤ 𝓝[uIcc 0 1] 0:=by
    apply nhdsWithin_le_of_mem;rw [uIcc_of_le zero_le_one];exact Filter.mem_of_superset (Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioc_subset_Icc_self
  exact c.mono_left e

theorem boundary_finite_part (p:Params) {l:ℂ} (hg:good p l) (hl:‖l‖≤1) (hs:‖slope p l‖≤1):
    Tendsto (subK p l) (𝓝[>] 0) (𝓝 (finiteK p l)):=by
  have cy:Tendsto (Y p l) (𝓝[>] 0) (𝓝 (Y p l 0)):=(dY p l 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [y0] at cy
  have cu:Continuous (fun x:ℝ=>(U p x:ℂ)):=by unfold U;fun_prop
  have ch:Continuous (fun x:ℝ=>(h p x:ℂ)):=by unfold h;fun_prop
  have u:Tendsto (fun x:ℝ=>(U p x:ℂ)) (𝓝[>] 0) (𝓝 1):=by simpa [U] using (cu.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have f:Tendsto (fun x:ℝ=>(h p x:ℂ)) (𝓝[>] 0) (𝓝 1):=by simpa [h] using (ch.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have lg:Tendsto (fun x:ℝ=>((Real.log x*x^2:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0):=by
    have q:=tendsto_log_mul_rpow_nhdsGT_zero (r:=2) (by norm_num)
    simpa [Real.rpow_two,Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp q
  let v:=finiteZ p l
  have core:=((f.const_mul (-2*(beta p:ℂ))).mul cy).sub (((finiteZ_at_UV p hg hl hs).const_mul l).div u one_ne_zero)
  have err:=(lg.const_mul (l^2*source p l*(beta p:ℂ))).div u one_ne_zero
  have D:=core.add err
  simp only [mul_one,div_one,mul_zero,zero_div,add_zero] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x px x1
  change 0<x at px
  have ux:(U p x:ℂ)≠0:=ofReal_ne_zero.mpr (exterior p ⟨px.le,x1.le⟩).1.ne'
  change (-2*(beta p:ℂ)*(h p x:ℂ))*Y p l x-l*finiteZ p l x/(U p x:ℂ)+
    l^2*source p l*(beta p:ℂ)*((Real.log x*x^2:ℝ):ℂ)/(U p x:ℂ)=_
  unfold subK K;rw [split_Z p hg px x1.le];push_cast;field_simp [ux];unfold U;push_cast;ring

theorem uniform_finiteZ (p:Params) {l:ℂ} (hg:good p l) (hl:‖l‖≤1) (hs:‖slope p l‖≤1):
    ‖finiteZ p l 0‖≤1+∫x in (0:ℝ)..1,major p x:=by
  have bound:=intervalIntegral.norm_integral_le_of_norm_le zero_le_one (.of_forall (fun x hx=>rem_bound p hg hl hs hx)) (major_int p)
  unfold finiteZ;apply (norm_add_le ..).trans
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (u_range p (x:=1) ⟨by norm_num,le_rfl⟩).1]
  exact add_le_add (pow_le_one₀ (u_range p (x:=1) ⟨by norm_num,le_rfl⟩).1.le (u_range p (x:=1) ⟨by norm_num,le_rfl⟩).2) bound
#print axioms boundary_finite_part
#print axioms uniform_finiteZ
end AdS5CFT4.Gauge.RNVector.Hot
