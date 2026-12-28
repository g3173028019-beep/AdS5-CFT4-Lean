import AdS5CFT4.Gauge.STUHelicalExteriorAreal
/-! Physical metric reconstruction of the finite-k dual field
in regular EF coordinates. In areal static coordinates,
h_t=−(f/(cR³))∂_r y/k and h_r=−(c/(fR³))∂_t y/k.
Since v=t−T(u), dt=dv−(c/f)dr, the singular terms in h_r
cancel exactly. UV no-source and finite horizon metric are
then consequences of the selected dual field endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalExterior
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology
def metricT(Q:Charge)(h k:ℝ)(s:ℂ)(a da:ℝ→Four)(u:ℝ):ℂ:=
  efMom Q h s a da u 0/(k:ℂ)
def metricR(Q:Charge)(h k u:ℝ)(da:ℝ→Four):ℂ:=
  -(u^2/h*alphaMetric Q h u:ℝ)*da u 0/(k:ℂ)
theorem actual_metric_EF(Q:Charge)(h k:ℝ)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hk:k≠0)(s:ℂ)(a da:ℝ→Four)
    {u:ℝ}(hu:u∈ex):
    let D:=physicalData Q h u hp qp temp hu
    -- EF factor removed from the static reconstruction.
    let ht:ℂ:=(compactK Q h u 0:ℝ)*(da u 0-s/(black Q h u:ℂ)*a u 0)/(k:ℂ)
    let hr:ℂ:= -(wy D:ℝ)*s*a u 0/(k:ℂ)
    ht=metricT Q h k s a da u ∧ hr-(D.c/D.f:ℝ)*ht=metricR Q h k u da:=by
  dsimp only
  let D:=physicalData Q h u hp qp temp hu
  have L:black Q h u=u^2/h*D.f/D.c:=by
    have E:=STUTensor.actual_lapse_compact (Q:=Q) (L:=(1:ℝ)) (by norm_num) hp qp hu.1
    simpa [D,physicalData,black,STURCurrentMode.black] using E
  have A:alpha Q h u 0=1/D.R^3:=alpha_actual Q h hp qp temp hu 0
  have A0:alphaMetric Q h u=1/D.R^3:=alphaMetric_actual hp qp hu
  refine ⟨?_,?_⟩
  · unfold metricT efMom compactK
    push_cast
    have B0:(black Q h u:ℂ)≠0:=ofReal_ne_zero.mpr (STURCurrentMode.black_positive hp qp temp ⟨hu.1.le,hu.2⟩).ne'
    field_simp [B0,ofReal_ne_zero.mpr hk]
  · change -(wy D:ℂ)*s*a u 0/(k:ℂ)-
      (D.c/D.f:ℝ)*((compactK Q h u 0:ℝ)*(da u 0-s/(black Q h u:ℂ)*a u 0)/(k:ℂ))=metricR Q h k u da
    unfold metricR compactK wy
    rw [A,A0,L]
    push_cast
    field_simp [ofReal_ne_zero.mpr hk,ofReal_ne_zero.mpr hp.ne',ofReal_ne_zero.mpr hu.1.ne',
      ofReal_ne_zero.mpr D.Rpos.ne',ofReal_ne_zero.mpr D.fpos.ne',ofReal_ne_zero.mpr D.cpos.ne'] <;>ring
theorem metric_T_UV{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:UV m)(hk:k≠0):
    Tendsto (metricT Q h k s m.a m.da) (𝓝[>] 0) (𝓝 0):=by
  change Tendsto (fun u=>efMom Q h s m.a m.da u 0/(k:ℂ)) (𝓝[>] 0) (𝓝 0)
  simpa only [zero_div] using (metric_UV_mom D).div_const (k:ℂ)
theorem metric_R_UV{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:UV m):
    Tendsto (fun u=>metricR Q h k u m.da) (𝓝[>] 0) (𝓝 0):=by
  have A:=alphaMetric_UV Q h hp qp
  have T:Tendsto (fun u:ℝ=>(u:ℂ)^2/(h:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    have C:Continuous (fun u:ℝ=>(u:ℂ)^2/(h:ℂ)):=by fun_prop
    simpa using C.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa [metricR,alpha,neg_mul] using (((T.mul A).mul D.ydJet).neg).div_const (k:ℂ)
theorem metric_T_IR{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:IR m):
    Tendsto (metricT Q h k s m.a m.da) (𝓝[<] 1)
      (𝓝 (-s*(alpha Q h 1 0:ℂ)*D.aH 0/(k:ℂ))):=by
  change Tendsto (fun u=>efMom Q h s m.a m.da u 0/(k:ℂ)) (𝓝[<] 1) _
  exact (IR_mom D 0).div_const (k:ℂ)
theorem metric_R_IR{Q:Charge}{h:ℝ}{hp:0<h}{qp:∀i,0≤Q i}
    {temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h}{k:ℝ}{s:ℂ}{m:EFMode Q h hp qp temp k s}
    (D:IR m):
    Tendsto (fun u=>metricR Q h k u m.da) (𝓝[<] 1)
      (𝓝 (-(1/h*alphaMetric Q h 1:ℝ)*D.dH 0/(k:ℂ))):=by
  have A:=alpha_IR Q h hp qp 0
  have T:Tendsto (fun u:ℝ=>(u:ℂ)^2/(h:ℂ)) (𝓝[<] 1) (𝓝 (1/(h:ℂ))):=by
    have C:Continuous (fun u:ℝ=>(u:ℂ)^2/(h:ℂ)):=by fun_prop
    simpa using C.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  simpa [metricR,alpha,neg_mul] using (((T.mul A).mul (D.dJet 0)).neg).div_const (k:ℂ)
#print axioms actual_metric_EF
#print axioms metric_T_UV
#print axioms metric_R_IR
end AdS5CFT4.Gauge.STUHelicalExterior
