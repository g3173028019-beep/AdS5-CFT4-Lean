import AdS5CFT4.Gauge.STUOpticalAllRawRead
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology

theorem opt_u_log_zero:Tendsto (fun u:ℝ=>u*Real.log u) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
theorem opt_raw_momentum_times_u{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp))(i:Fin 3):
    Tendsto (fun u:ℝ=>(u:ℂ)*efMomentum Q h s m.a m.da u i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=optical_actual_ef_finite m hp qp temp D i
  have T:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have R:=(T.mul L).add (opt_u_log_zero.smul (tendsto_const_nhds (x:=s^2*D.src i)))
  simp only [zero_mul,zero_smul,add_zero] at R
  apply R.congr
  intro u
  change (u:ℂ)*(efMomentum Q h s m.a m.da u i-Real.log u • (s^2*D.src i))+(u*Real.log u) • (s^2*D.src i)=_
  simp only [Complex.real_smul,Complex.ofReal_mul];ring

theorem opt_ef_uv_derivative_limit{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp))(i:Fin 3):
    Tendsto (fun u=>m.da u i) (𝓝[>] (0:ℝ)) (𝓝 (s*D.src i/(h:ℂ))) :=by
  have h0:(h:ℂ)≠0:=ofReal_ne_zero.mpr hp.ne'
  have A:=αbar_uv Q h qp i
  have B:=black_uv Q h qp
  have C:=opt_raw_momentum_times_u m hp qp temp D i
  have E:=optical_actual_ef_source m hp qp temp D i
  have F:=(C.div (A.mul B) (mul_ne_zero h0 h0)).add ((E.const_mul s).div B h0)
  simp only [zero_div,zero_add] at F
  apply F.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
  change (u:ℂ)*efMomentum Q h s m.a m.da u i/((αbar Q h u i:ℂ)*(black Q h u:ℂ))+s*m.a u i/(black Q h u:ℂ)=m.da u i
  unfold efMomentum K
  rw [←αbar_actual Q h hu.1.ne' i]
  have A0:(α Q h u i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp hu.1 i).ne'
  have B0:(black Q h u:ℂ)≠0:=ofReal_ne_zero.mpr (black_positive hp qp temp ⟨hu.1.le,hu.2⟩).ne'
  push_cast;field_simp [A0,B0,ofReal_ne_zero.mpr hu.1.ne'] <;>ring

theorem opt_ef_uv_source_log_rate{Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(D:OpticalUVData (canonical m hp qp temp))(i:Fin 3):
    Tendsto (fun u:ℝ=>Real.log u • (m.a u i-D.src i)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  let f(u:ℝ):ℂ:=if u≤0 then D.src i else m.a u i
  have f0:f 0=D.src i:=by simp [f]
  have J (u:ℝ)(hu:u∈exterior):HasDerivAt f (m.da u i) u:=by
    apply (m.aj u hu i).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    simp [f,not_le.mpr (show 0<t from ht)]
  have C:ContinuousWithinAt f exterior (0:ℝ):=by
    change Tendsto f _ (𝓝 (f 0))
    rw [f0]
    apply ((optical_actual_ef_source m hp qp temp D i).mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with u (hu:u∈exterior)
    simp [f,not_le.mpr hu.1]
  have H:Tendsto (fun u=>deriv f u) (𝓝[>] (0:ℝ)) (𝓝 (s*D.src i/(h:ℂ))) :=by
    apply (opt_ef_uv_derivative_limit m hp qp temp D i).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u hu
    exact (J u hu).deriv.symm
  have F:=hasDerivWithinAt_Ici_of_tendsto_deriv (fun u hu=>(J u hu).differentiableAt.differentiableWithinAt) C (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) H
  have Q:=(hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ)∉Ioi 0 by simp)).mp (F.mono Ioi_subset_Ici_self)
  have L:=opt_u_log_zero.smul Q
  simp only [zero_smul] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
  rw [slope_def_module,sub_zero,f0,show f u=m.a u i by simp [f,not_le.mpr hu],smul_smul]
  congr 1;field_simp [hu.ne']
#print axioms opt_ef_uv_derivative_limit
#print axioms opt_ef_uv_source_log_rate
end AdS5CFT4.Gauge.STUOpticalAll
