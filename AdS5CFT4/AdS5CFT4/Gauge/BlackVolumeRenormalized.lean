import AdS5CFT4.Gauge.BlackVolumeLateTime
import AdS5CFT4.Gauge.BlackVolumeExcess
/-! Selected homogeneous two-sided black-D3 volume extremal
branch: actual UV-subtracted volume, true late-time leading
slope. Reflection doubles both the half-volume and boundary
clock τ, so the coefficient is the same for summed boundary
time t_L+t_R. The global maximality of all spacelike slices,
and CV as a definition of boundary complexity, are not claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackVolume
open Real Set Filter MeasureTheory Matrix
open scoped Interval Topology Matrix
def cutoffVolume(b x:ℝ):ℝ:=(∫u in (0:ℝ)..x,volumeKernel b u)-rad b x^3/3
def renormVolume(b:ℝ):ℝ:=mom b*timeTotal b+excessTotal b-rad b 0^3/3
theorem volume_reference_jet {b x:ℝ}(h:0<b+x):
    HasDerivAt (fun u=>rad b u^3/3) (1/(4*rad b x)) x:=by
  apply (((radial_jet h).pow 3).div_const 3).congr_deriv
  have A:0<rad b x:=rad_pos h
  norm_num [radD]
  field_simp [A.ne'] <;>ring
theorem actual_cutoff_volume {b x:ℝ}(hb:b∈Ioo (1/2:ℝ) 1)(hx:0<x):
    cutoffVolume b x=mom b*timeCurve b x+(∫u in (0:ℝ)..x,excess b u)-rad b 0^3/3:=by
  have I:IntervalIntegrable (timeKernel b) volume 0 x:=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le |>.2 ((all_time_integrable hb).mono_set Ioc_subset_Ioi_self)
  have E:IntervalIntegrable (excess b) volume 0 x:=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le |>.2 ((all_excess_integrable hb).mono_set Ioc_subset_Ioi_self)
  have C:ContinuousOn (fun u:ℝ=>1/(4*rad b u)) (Icc 0 x):=by
    have H:ContinuousOn (rad b) (Icc 0 x):=by unfold rad;fun_prop
    apply continuousOn_const.div (H.const_mul 4)
    intro u hu
    have A:0<rad b u:=rad_pos (by linarith [hb.1,hu.1])
    positivity
  have J:=C.intervalIntegrable_of_Icc (μ:=volume) hx.le
  have R:(∫u in (0:ℝ)..x,1/(4*rad b u))=rad b x^3/3-rad b 0^3/3:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>volume_reference_jet (b:=b) (x:=u)
        (by rw [uIcc_of_le hx.le] at hu;linarith [hb.1,hu.1])) J]
  unfold cutoffVolume timeCurve
  rw [intervalIntegral.integral_congr_Ioo_of_le hx.le (fun u hu=>actual_density_split hb hu.1)]
  rw [intervalIntegral.integral_add ((I.const_mul _).add J) E,intervalIntegral.integral_add (I.const_mul _) J,
    intervalIntegral.integral_const_mul,R]
  ring
theorem actual_volume_limit {b:ℝ}(hb:b∈Ioo (1/2:ℝ) 1):
    Tendsto (cutoffVolume b) atTop (𝓝 (renormVolume b)):=by
  have A:=(actual_time_limit hb).const_mul (mom b)
  have B:Tendsto (fun x=>∫u in (0:ℝ)..x,excess b u) atTop (𝓝 (excessTotal b)):=
    intervalIntegral_tendsto_integral_Ioi 0 (all_excess_integrable hb) tendsto_id
  have H:=(A.add B).sub_const (rad b 0^3/3)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (actual_cutoff_volume hb hx).symm
theorem leading_ratio:Tendsto (fun b=>renormVolume b/boundaryTime b) (𝓝[>] (1/2:ℝ)) (𝓝 (1/2)):=by
  have W:=boundary_time_diverges
  have I:Tendsto (fun b=>(boundaryTime b)⁻¹) (𝓝[>] (1/2:ℝ)) (𝓝 0):=tendsto_inv_atTop_zero.comp W
  have P:Tendsto mom (𝓝[>] (1/2:ℝ)) (𝓝 (1/2)):=by
    have C:Continuous mom:=by unfold mom;fun_prop
    have H: Tendsto mom (𝓝[>] (1/2:ℝ)) (𝓝 (mom (1/2))) := (C.continuousAt (x:=(1/2:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rw [bottleneck_at_half] at H
    exact H
  have E:Tendsto (fun b=>excessTotal b*(boundaryTime b)⁻¹) (𝓝[>] (1/2:ℝ)) (𝓝 0):=by
    have S:=I.norm.const_mul 3
    simp only [norm_zero,mul_zero] at S
    apply squeeze_zero_norm' _ S
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1/2:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(1/2:ℝ)<3/4))] with b hb h3
    have hC:b<(3/4:ℝ):=h3
    have B:=uniform_excess ⟨hb,hC.trans (by norm_num:(3/4:ℝ)<1)⟩ hC.le
    rw [norm_mul,Real.norm_of_nonneg B.1]
    exact mul_le_mul_of_nonneg_right B.2 (norm_nonneg _)
  have R:Continuous (fun b=>rad b 0^3/3):=by unfold rad;fun_prop
  have A:=((R.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1/2:ℝ)))).mul I)
  have B:=((P.mul (shift_cont.tendsto.mono_left nhdsWithin_le_nhds)).mul I)
  have H:=((P.add E).sub A).sub B
  simp only [mul_zero,add_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [(tendsto_atTop.mp W 1)] with b hb
  unfold renormVolume boundaryTime
  field_simp [show timeTotal b+clockShift b≠0 from (show timeTotal b+clockShift b≠0 by
    have h:1≤timeTotal b+clockShift b:=hb;linarith)] <;>ring
theorem physical_induced_volume (L r w:ℝ)(hl:0<L)(hr:0<r)(hw:0≤2*w-AdS5CFT4.Gauge.NeutralScalar.F r*w^2):
    sqrt ((L^2) • induced r w).det=L^4*volumeDensity r w:=by
  rw [Matrix.det_smul,Fintype.card_fin,show (L^2)^4=(L^4)^2 by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hl.le _),measured_volume hr hw]
theorem classical_CV_rate {L H G:ℝ}(hl:0<L)(hh:0<H)(hg:0<G):
    H^4/(2*G*L^5)=(8*π/3)*(3*H^4/(16*π*G*L^5)):=by
  field_simp [hl.ne',hg.ne',hh.ne',pi_ne_zero] <;>ring
#print axioms actual_cutoff_volume
#print axioms actual_volume_limit
#print axioms leading_ratio
#print axioms physical_induced_volume
#print axioms classical_CV_rate
end AdS5CFT4.Gauge.BlackVolume
