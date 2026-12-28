import AdS5CFT4.Gauge.STUHelicalExteriorEF
/-! Selected source-free UV branch and actual regular incoming EF
endpoints for four fields. Gauge amplitudes O(u²) and derivative
O(u) are the ordinary AdS5 Maxwell normalizable branch. The
dual metric amplitude and first derivative remain finite, giving
vanishing dual canonical momentum since α0~u³. Explicit metric
source reconstruction is separated below. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate BigOperators
theorem alphaMetric_cont(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i):
    Continuous (alphaMetric Q h):=by
  unfold alphaMetric
  have C:Continuous (fun u:ℝ=>u^3):=continuous_id.pow _
  have D:Continuous (fun u:ℝ=>h^3*sqrt (STUTensor.g Q h u)):=by
    unfold STUTensor.g;fun_prop
  exact C.div D (fun u=>(mul_pos (pow_pos hp _) (sqrt_pos.mpr (STUTensor.g_pos qp h u))).ne')
theorem alphaMetric_zero(Q:Charge)(h:ℝ):alphaMetric Q h 0=0:=by simp [alphaMetric]
theorem alpha_horizon(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 4):
    ContinuousAt (fun u=>alpha Q h u i) 1:=by
  cases i using Fin.cases with
  | zero => exact (alphaMetric_cont Q h hp qp).continuousAt
  | succ j => exact STURCurrentMode.continuous_alpha_horizon Q h qp j
theorem alphaMetric_UV(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i):
    Tendsto (fun u=>(alpha Q h u 0:ℂ)) (𝓝[>] 0) (𝓝 0):=by
  have C:ContinuousAt (fun u=>(alphaMetric Q h u:ℂ)) 0:=
    Complex.continuous_ofReal.continuousAt.comp (alphaMetric_cont Q h hp qp).continuousAt
  simpa [alpha,alphaMetric_zero] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
theorem alpha_IR(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 4):
    Tendsto (fun u=>(alpha Q h u i:ℂ)) (𝓝[<] 1) (𝓝 (alpha Q h 1 i:ℂ)):=
  (Complex.continuous_ofReal.continuousAt.comp (alpha_horizon Q h hp qp i)).tendsto.mono_left nhdsWithin_le_nhds
theorem K_IR(Q:Charge)(h:ℝ)(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 4):
    Tendsto (fun u=>(compactK Q h u i:ℂ)) (𝓝[<] 1) (𝓝 0):=by
  have B: Tendsto (fun u=>(black Q h u:ℂ)) (𝓝[<] 1) (𝓝 0):=by
    have C:=Complex.continuous_ofReal.continuousAt.comp ((STURCurrentMode.black_cont Q h qp).continuousAt (x:=(1:ℝ)))
    simpa [black,STURCurrentMode.black_one,Function.comp_def] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simpa [compactK] using (alpha_IR Q h hp qp i).mul B
structure UV{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}(m:EFMode Q h hp qp temp k s) where
  a2 : CVec
  d1 : CVec
  y0 : ℂ
  yd0 : ℂ
  aJet : ∀i:Fin 3,Tendsto (fun u:ℝ=>m.a u i.succ/(u:ℂ)^2) (𝓝[>] 0) (𝓝 (a2 i))
  dJet : ∀i:Fin 3,Tendsto (fun u:ℝ=>m.da u i.succ/(u:ℂ)) (𝓝[>] 0) (𝓝 (d1 i))
  yJet : Tendsto (fun u=>m.a u 0) (𝓝[>] 0) (𝓝 y0)
  ydJet : Tendsto (fun u=>m.da u 0) (𝓝[>] 0) (𝓝 yd0)
structure IR{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}(m:EFMode Q h hp qp temp k s) where
  aH : Four
  dH : Four
  aJet : ∀i:Fin 4,Tendsto (fun u=>m.a u i) (𝓝[<] 1) (𝓝 (aH i))
  dJet : ∀i:Fin 4,Tendsto (fun u=>m.da u i) (𝓝[<] 1) (𝓝 (dH i))
theorem gauge_UV_field{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:UV m)(i:Fin 3):Tendsto (fun u=>m.a u i.succ) (𝓝[>] 0) (𝓝 0):=by
  have T:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have J:=(D.aJet i).mul (T.pow 2)
  simp only [zero_pow (by decide:(2:ℕ)≠0),mul_zero] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
  field_simp [ofReal_ne_zero.mpr hu.ne']
theorem gauge_UV_mom{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:UV m)(i:Fin 3):
    Tendsto (fun u=>efMom Q h s m.a m.da u i.succ) (𝓝[>] 0) (𝓝 ((h:ℂ)^2*D.d1 i)):=by
  have T:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have A:=STURCurrentMode.αbar_uv Q h qp i
  have B:=STURCurrentMode.black_uv Q h qp
  have J:=((A.mul B).mul (D.dJet i)).sub ((((A.const_mul s).mul (D.aJet i))).mul T)
  simp only [mul_zero,sub_zero,←pow_two] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
  unfold efMom compactK alpha black
  simp only [Fin.cases_succ]
  rw [←STURCurrentMode.αbar_actual Q h hu.ne' i]
  push_cast
  field_simp [ofReal_ne_zero.mpr hu.ne'] <;>ring
theorem metric_UV_mom{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:UV m):Tendsto (fun u=>efMom Q h s m.a m.da u 0) (𝓝[>] 0) (𝓝 0):=by
  have A:=alphaMetric_UV Q h hp qp
  have B:=STURCurrentMode.black_uv Q h qp
  have J:=((A.mul B).mul D.ydJet).sub ((A.const_mul s).mul D.yJet)
  simpa [efMom,compactK,black] using J
theorem IR_mom{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:IR m)(i:Fin 4):
    Tendsto (fun u=>efMom Q h s m.a m.da u i) (𝓝[<] 1) (𝓝 (-s*(alpha Q h 1 i:ℂ)*D.aH i)):=by
  have A:=alpha_IR Q h hp qp i
  have B:=K_IR Q h hp qp i
  unfold efMom
  simpa only [zero_mul,zero_sub,neg_mul] using (B.mul (D.dJet i)).sub (((A.const_mul s).mul (D.aJet i)))
#print axioms gauge_UV_mom
#print axioms metric_UV_mom
#print axioms IR_mom
end AdS5CFT4.Gauge.STUHelicalExterior
