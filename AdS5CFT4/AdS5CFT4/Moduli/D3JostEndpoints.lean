import AdS5CFT4.Moduli.D3JostContinuity

/-! Endpoint normalization of the rotated Laplace integral. The
origin amplitude and the asymptotic plane-wave amplitude are taken
on the same branch and with the same absolute flux scale. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter MeasureTheory
open scoped Topology
def phase(x:ℝ):ℂ:=Complex.exp (I*(x:ℂ))
def freeG(x:ℝ):ℂ:=phase x*moment (2*x) 1/(Z:ℂ)
theorem moment20:moment 2 0=(Z:ℂ) :=by
  have e:moment 2 0=(((2:ℝ)^p:ℝ):ℂ)*((∫t in Ioi (0:ℝ),base t):ℝ) :=by
    simp only [moment,integrand,ray,Complex.ofReal_zero,mul_zero,zero_mul,add_zero,
      ←Complex.ofReal_cpow (by norm_num:(0:ℝ)≤2)]
    rw [integral_mul_const,integral_complex_ofReal,mul_comm]
  rw [e,base_integral,←Complex.ofReal_mul]
  congr 1
  have q:(2:ℝ)^p=2*sqrt 2:=by
    rw [show p=1+1/2 by norm_num [p],Real.rpow_add (by norm_num),Real.rpow_one,
      ←Real.sqrt_eq_rpow]
  rw [q,Z,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)];ring

private theorem toward_edge : Tendsto (fun x:ℝ↦(2*x,(1:ℝ))) (𝓝[>] 0) (𝓝[Box] (0,1)) :=by
  have xs:Tendsto (fun x:ℝ↦2*x) (𝓝[>] 0) (𝓝 0):=by
    simpa using (tendsto_id.const_mul 2 : Tendsto _ (𝓝 (0:ℝ)) _).mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨xs.prodMk_nhds tendsto_const_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x xpos xlt
  change 0<x at xpos;change x<1 at xlt
  change (0≤2*x ∧ 2*x≤2) ∧ 0≤(1:ℝ) ∧ (1:ℝ)≤1
  exact ⟨⟨by linarith,by linarith⟩,by norm_num⟩
private theorem toward_infty : Tendsto (fun x:ℝ↦((2:ℝ),1/x)) atTop (𝓝[Box] (2,0)) :=by
  have oi:Tendsto (fun x:ℝ↦1/x) atTop (𝓝 0):=by simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x:ℝ↦x⁻¹) atTop (𝓝 0))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_const_nhds.prodMk_nhds oi,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  change (0≤(2:ℝ) ∧ (2:ℝ)≤2) ∧ 0≤1/x ∧ 1/x≤1
  exact ⟨by norm_num,⟨by positivity,(div_le_one (by linarith)).mpr hx⟩⟩
theorem endpoints:
    Tendsto (fun x:ℝ↦moment (2*x) 1) (𝓝[>] 0) (𝓝 (moment 0 1)) ∧
    Tendsto (fun x:ℝ↦moment 2 (1/x)) atTop (𝓝 (Z:ℂ)) :=by
  have h0:(0,1)∈Box:=⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩
  have h1:(2,0)∈Box:=⟨⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩
  have one : Tendsto (fun x:ℝ↦moment (2*x) 1) (𝓝[>] 0) (𝓝 (moment 0 1)) :=
    Filter.Tendsto.comp (g:=fun q:ℝ×ℝ↦moment q.1 q.2) (f:=fun x:ℝ↦(2*x,(1:ℝ))) (moment_box (0,1) h0) toward_edge
  have two : Tendsto (fun x:ℝ↦moment 2 (1/x)) atTop (𝓝 (moment 2 0)) :=
    Filter.Tendsto.comp (g:=fun q:ℝ×ℝ↦moment q.1 q.2) (f:=fun x:ℝ↦((2:ℝ),1/x)) (moment_box (2,0) h1) toward_infty
  exact ⟨one, moment20 ▸ two⟩

theorem free_origin:Tendsto freeG (𝓝[>] 0) (𝓝 freeDatum) :=by
  unfold freeG
  have ep:Continuous phase:=by unfold phase;fun_prop
  simpa [freeG,freeDatum,phase] using
    (((ep.tendsto 0).mono_left nhdsWithin_le_nhds).mul endpoints.1).div_const (Z:ℂ)
theorem outgoing_amplitude:
    Tendsto (fun x:ℝ↦freeG x/(phase x*((x^p:ℝ):ℂ))) atTop (𝓝 1) :=by
  have d:=(endpoints.2.div_const (Z:ℂ))
  rw [div_self (by exact_mod_cast positive_Z.ne')] at d
  apply d.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have sc:=scales hx 2 (1/x)
  rw [mul_comm x 2,show x*(1/x)=1 by field_simp] at sc
  have ex:phase x≠0:=Complex.exp_ne_zero _
  have nz:((x^p:ℝ):ℂ)≠0:=by exact_mod_cast (Real.rpow_pos_of_pos hx p).ne'
  have zz:(Z:ℂ)≠0:=by exact_mod_cast positive_Z.ne'
  rw [freeG,sc];field_simp

#print axioms outgoing_amplitude
end AdS5CFT4.Moduli.Absorb.Jost
