import AdS5CFT4.Gauge.STURCurrentModeAreal
/-! Physical original areal-radius source-free UV falloff and EF
horizon regularity bind the compact energy theorem. The two
independent UV derivative limits are standard normalizable
boundary data, not inferred by differentiating asymptotic symbols.
No finite positive-momentum scalar or full PDE stability claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology ComplexConjugate

theorem radial_uv {h:ℝ}(hp:0<h):Tendsto (fun y:ℝ=>h/y) (𝓝[>] (0:ℝ)) atTop:=by
  apply (tendsto_inv_nhdsGT_zero.const_mul_atTop hp).congr
  intro y;ring

theorem radial_ir {h:ℝ}(hp:0<h):
    Tendsto (fun y:ℝ=>h/y) (𝓝[<] (1:ℝ)) (𝓝[>] h):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (fun y:ℝ=>h/y) 1:=continuousAt_const.div continuousAt_id one_ne_zero
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with y hy yz
    exact exterior_areal hp ⟨yz,hy⟩

def arealUV {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (A2 D3:CVec)
    (U:∀i:Fin 3,Tendsto (fun r:ℝ=>(r:ℂ)^2*m.A r i) atTop (𝓝 (A2 i)))
    (V:∀i:Fin 3,Tendsto (fun r:ℝ=>(r:ℂ)^3*m.DA r i) atTop (𝓝 (D3 i))):
    UVData (compactEF m hp qp) where
  a2:=fun i=>A2 i/(h:ℂ)^2
  d1:=fun i=>-D3 i/(h:ℂ)^2
  aJet:=by
    intro i
    have E:=((U i).comp (radial_uv hp)).div_const ((h:ℂ)^2)
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with y (hy:0<y)
    unfold compactEF compactField
    simp only [Function.comp_apply,Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr hy.ne'] <;>ring
  dJet:=by
    intro i
    have E:=((V i).comp (radial_uv hp)).neg.div_const ((h:ℂ)^2)
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with y (hy:0<y)
    unfold compactEF compactDeriv
    simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr hy.ne'] <;>ring

def arealHorizon {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)(hp:0<h)(qp:∀i,0≤Q i)
    (Ah Dh:CVec)
    (U:∀i:Fin 3,Tendsto (fun r=>m.A r i) (𝓝[>] h) (𝓝 (Ah i)))
    (V:∀i:Fin 3,Tendsto (fun r=>m.DA r i) (𝓝[>] h) (𝓝 (Dh i))):
    HorizonData (compactEF m hp qp) where
  aH:=Ah
  dH:=fun i=>-(h:ℂ)*Dh i
  aJet:=fun i=>(U i).comp (radial_ir hp)
  dJet:=by
    intro i
    have D:ContinuousAt (fun y:ℝ=> -h/y^2) 1:=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (one_ne_zero:(1:ℝ)≠0))
    have C:ContinuousAt (fun y:ℝ=>((-h/y^2:ℝ):ℂ)) 1:=
      Complex.continuous_ofReal.continuousAt.comp D
    have E:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    simpa [compactEF,compactDeriv,Function.comp_def] using E.mul ((V i).comp (radial_ir hp))

theorem no_physical_three_R_growth {Q:Charge}{h:ℝ}{s:ℂ}(m:ArealEF Q h s)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(sp:0<s.re)
    (A2 D3 Ah Dh:CVec)
    (U:∀i:Fin 3,Tendsto (fun r:ℝ=>(r:ℂ)^2*m.A r i) atTop (𝓝 (A2 i)))
    (V:∀i:Fin 3,Tendsto (fun r:ℝ=>(r:ℂ)^3*m.DA r i) atTop (𝓝 (D3 i)))
    (F:∀i:Fin 3,Tendsto (fun r=>m.A r i) (𝓝[>] h) (𝓝 (Ah i)))
    (J:∀i:Fin 3,Tendsto (fun r=>m.DA r i) (𝓝[>] h) (𝓝 (Dh i))):
    ∀r>h,∀i:Fin 3,m.A r i=0:=by
  have E:=no_source_free_growth (compactEF m hp qp) hp qp temp sp
    (arealUV m hp qp A2 D3 U V) (arealHorizon m hp qp Ah Dh F J)
  intro r hr i
  have rp:0<r:=hp.trans hr
  have hy:h/r∈exterior:=⟨div_pos hp rp,(div_lt_one rp).mpr hr⟩
  have A:=E (h/r) hy i
  change m.A (h/(h/r)) i=0 at A
  rw [show h/(h/r)=r by field_simp [hp.ne',rp.ne']] at A
  exact A

#print axioms arealUV
#print axioms arealHorizon
#print axioms no_physical_three_R_growth
end AdS5CFT4.Gauge.STURCurrentMode
