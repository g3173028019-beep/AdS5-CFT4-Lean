import AdS5CFT4.Gauge.STURCurrentModeTransform
/-! Physical source-free/infalling endpoints of the exact homogeneous
three-current system. Arbitrary normalizable UV coefficients and
derivative data are allowed; their true regulated momenta are finite.
At the horizon the ordinary EF field and derivative are regular,
and the Killing-time factors decay for Re(s)>0. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set AdS5CFT4.Moduli.STU
open scoped Topology BigOperators ComplexConjugate

def αbar (Q:Charge)(h y:ℝ)(i:Fin 3):ℝ:=h*(H Q h y i)^2/sqrt (STUTensor.g Q h y)

theorem continuous_alphaBar (Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(i:Fin 3):
    Continuous (fun y=>αbar Q h y i):=by
  unfold αbar H
  have C:Continuous (fun y=>h*(1+STUTensor.a Q h i*y^2)^2):=by fun_prop
  have D:Continuous (fun y=>sqrt (STUTensor.g Q h y)):=by unfold STUTensor.g;fun_prop
  exact C.div D (fun y=>(sqrt_pos.mpr (STUTensor.g_pos qp h y)).ne')

theorem αbar_actual (Q:Charge)(h:ℝ){y:ℝ}(yn:y≠0)(i:Fin 3):
    y*α Q h y i=αbar Q h y i:=by unfold α αbar;field_simp [yn] <;>ring

theorem αbar_zero(Q:Charge)(h:ℝ)(i:Fin 3):αbar Q h 0 i=h:=by
  simp [αbar,H,STUTensor.g]

theorem black_zero(Q:Charge)(h:ℝ):black Q h 0=h:=by simp [black,STUTensor.lapseC,STUTensor.b,STUTensor.g]

theorem black_one(Q:Charge)(h:ℝ):black Q h 1=0:=by simp [black]

theorem continuous_alpha_horizon (Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(i:Fin 3):
    ContinuousAt (fun y=>α Q h y i) (1:ℝ):=by
  have C:ContinuousAt (fun y=>αbar Q h y i/y) (1:ℝ):=
    (continuous_alphaBar Q h qp i).continuousAt.div continuousAt_id one_ne_zero
  apply C.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (by norm_num:(0:ℝ)<1)] with y hy
  rw [←αbar_actual Q h hy.ne' i]
  field_simp [hy.ne']

theorem K_horizon (Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun y=>K Q h y i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (fun y=>K Q h y i) 1:=
    (continuous_alpha_horizon Q h qp i).mul (black_cont Q h qp).continuousAt
  simpa [K,black_one] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))

theorem αbar_uv (Q:Charge)(h:ℝ)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun y=>(αbar Q h y i:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (h:ℂ)):=by
  have C:ContinuousAt (fun y=>(αbar Q h y i:ℂ)) (0:ℝ):=
    Complex.continuous_ofReal.continuousAt.comp (continuous_alphaBar Q h qp i).continuousAt
  simpa [αbar_zero] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem black_uv (Q:Charge)(h:ℝ)(qp:∀i,0≤Q i):
    Tendsto (fun y=>(black Q h y:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (h:ℂ)):=by
  have C:ContinuousAt (fun y=>(black Q h y:ℂ)) (0:ℝ):=
    Complex.continuous_ofReal.continuousAt.comp (black_cont Q h qp).continuousAt
  simpa [black_zero] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

structure UVData {Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s) where
  a2:CVec
  d1:CVec
  aJet:∀i:Fin 3,Tendsto (fun y:ℝ=>m.a y i/(y:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (a2 i))
  dJet:∀i:Fin 3,Tendsto (fun y:ℝ=>m.da y i/(y:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (d1 i))

structure HorizonData {Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s) where
  aH:CVec
  dH:CVec
  aJet:∀i:Fin 3,Tendsto (fun y=>m.a y i) (𝓝[<] (1:ℝ)) (𝓝 (aH i))
  dJet:∀i:Fin 3,Tendsto (fun y=>m.da y i) (𝓝[<] (1:ℝ)) (𝓝 (dH i))

theorem UV_field {Q:Charge}{h:ℝ}{s:ℂ}{m:EFMode Q h s}(D:UVData m)(i:Fin 3):
    Tendsto (fun y=>m.a y i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have T:Tendsto (fun y:ℝ=>(y:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have J:=(D.aJet i).mul (T.pow 2)
  simp only [zero_pow (by decide:(2:ℕ)≠0),mul_zero] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with y (hy:0<y)
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne']

theorem UV_momentum {Q:Charge}{h:ℝ}{s:ℂ}{m:EFMode Q h s}
    (D:UVData m)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun y=>efMomentum Q h s m.a m.da y i) (𝓝[>] (0:ℝ)) (𝓝 ((h:ℂ)^2*D.d1 i)):=by
  have T:Tendsto (fun y:ℝ=>(y:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have A:=αbar_uv Q h qp i
  have B:=black_uv Q h qp
  have J:=((A.mul B).mul (D.dJet i)).sub ((((A.const_mul s).mul (D.aJet i))).mul T)
  simp only [mul_zero,sub_zero,←pow_two] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with y (hy:0<y)
  unfold efMomentum K
  rw [←αbar_actual Q h hy.ne' i]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hy.ne'] <;>ring

theorem IR_momentum {Q:Charge}{h:ℝ}{s:ℂ}{m:EFMode Q h s}
    (D:HorizonData m)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun y=>efMomentum Q h s m.a m.da y i) (𝓝[<] (1:ℝ)) (𝓝 (-s*(α Q h 1 i:ℂ)*D.aH i)):=by
  have A:=Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((continuous_alpha_horizon Q h qp i).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
  have K0:=Complex.continuous_ofReal.continuousAt.tendsto.comp (K_horizon Q h qp i)
  unfold efMomentum
  simpa only [Complex.ofReal_zero,zero_mul,zero_sub,neg_mul,Function.comp_apply] using
    (K0.mul (D.dJet i)).sub (((A.const_mul s).mul (D.aJet i)))

theorem UV_work {Q:Charge}{h:ℝ}{s:ℂ}{m:EFMode Q h s}
    (D:UVData m)(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):
    Tendsto (workC (canonical m hp qp temp)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=multiplier_uv hp qp temp s
  have U(i:Fin 3):Tendsto (fun y=>(canonical m hp qp temp).U y i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [canonical] using L.mul (UV_field D i)
  have J(i:Fin 3):Tendsto (fun y=>(canonical m hp qp temp).J y i) (𝓝[>] (0:ℝ)) (𝓝 ((h:ℂ)^2*D.d1 i)):=by
    simpa [canonical] using L.mul (UV_momentum D qp i)
  have S(i:Fin 3):Tendsto (fun y=>conj ((canonical m hp qp temp).U y i)*(canonical m hp qp temp).J y i) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (Complex.continuous_conj.continuousAt.tendsto.comp (U i)).mul (J i)
  have E:=((S 0).add (S 1)).add (S 2)
  simp only [add_zero] at E
  apply E.congr
  intro y;unfold workC;norm_num [Fin.sum_univ_three]

theorem IR_work {Q:Charge}{h:ℝ}{s:ℂ}{m:EFMode Q h s}
    (D:HorizonData m)(hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (sp:0<s.re):
    Tendsto (workC (canonical m hp qp temp)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have L:=multiplier_decay hp qp temp sp
  have U(i:Fin 3):Tendsto (fun y=>(canonical m hp qp temp).U y i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa [canonical] using L.mul (D.aJet i)
  have J(i:Fin 3):Tendsto (fun y=>(canonical m hp qp temp).J y i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa [canonical] using L.mul (IR_momentum D qp i)
  have S(i:Fin 3):Tendsto (fun y=>conj ((canonical m hp qp temp).U y i)*(canonical m hp qp temp).J y i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa using (Complex.continuous_conj.continuousAt.tendsto.comp (U i)).mul (J i)
  have E:=((S 0).add (S 1)).add (S 2)
  simp only [add_zero] at E
  apply E.congr
  intro y;unfold workC;norm_num [Fin.sum_univ_three]

theorem no_source_free_growth {Q:Charge}{h:ℝ}{s:ℂ}(m:EFMode Q h s)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (sp:0<s.re)(UV:UVData m)(IR:HorizonData m):
    ∀y∈exterior,∀i:Fin 3,m.a y i=0:=by
  have E:=no_growth_at_work (canonical m hp qp temp) hp qp temp sp
    (UV_work UV hp qp temp) (IR_work IR hp qp temp sp)
  intro y hy i
  exact (mul_eq_zero.mp (E y hy i).1).resolve_left (multiplier_nonzero Q h s y)

#print axioms UV_momentum
#print axioms IR_work
#print axioms no_source_free_growth
end AdS5CFT4.Gauge.STURCurrentMode
