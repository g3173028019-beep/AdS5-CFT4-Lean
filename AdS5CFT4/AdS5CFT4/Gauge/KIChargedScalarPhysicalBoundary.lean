import AdS5CFT4.Gauge.KIChargedScalarStability
/-! Physical original mode Φ=√u R. The chosen positive
canonical field U=(H/v)R has actual first derivative,
and the no-log UV/source-free and EF-regular horizon
data transfer by finite smooth factors; these endpoint
hypotheses are not abstract work assumptions. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged
open Real Complex Filter Set
open scoped Topology
def ratio(P:Parameters)(j:Branch)(u:ℝ):ℝ:=shape P j u/factor P j u
def ratioD(P:Parameters)(j:Branch)(u:ℝ):ℝ:=
  (12*e P j*u*factor P j u-shape P j u*dv (c P j) u)/factor P j u^2
theorem ratio_jet(P:Parameters)(j:Branch)(u:ℝ):
    HasDerivAt (ratio P j) (ratioD P j u) u:=
  (H_jet (a P j) (e P j) u).div (v_jet (c P j) u) (v_pos (c_nn P j) u).ne'
theorem ratio_cont(P:Parameters)(j:Branch):Continuous (ratio P j):=by
  have A:Continuous (shape P j):=by unfold shape H;fun_prop
  have B:Continuous (factor P j):=by unfold factor v;fun_prop
  exact A.div B (fun u=>(v_pos (c_nn P j) u).ne')
theorem ratioD_cont(P:Parameters)(j:Branch):Continuous (ratioD P j):=by
  have A:Continuous (fun u:ℝ=>12*e P j*u*factor P j u-shape P j u*dv (c P j) u):=by
    unfold shape factor H dv v;fun_prop
  have B:Continuous (fun u:ℝ=>factor P j u^2):=by unfold factor v;fun_prop
  exact A.div B (fun u=>pow_ne_zero _ (v_pos (c_nn P j) u).ne')
theorem ratio_limit(P:Parameters)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u)):
    Tendsto (fun s=>(ratio P j s:ℂ)) l (𝓝 (ratio P j u:ℂ)):=by
  have E:=Complex.continuous_ofReal.comp (ratio_cont P j)
  simpa [Function.comp_def] using E.continuousAt.tendsto.comp h
theorem ratioD_limit(P:Parameters)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u)):
    Tendsto (fun s=>(ratioD P j s:ℂ)) l (𝓝 (ratioD P j u:ℂ)):=by
  have E:=Complex.continuous_ofReal.comp (ratioD_cont P j)
  simpa [Function.comp_def] using E.continuousAt.tendsto.comp h
def Ufield(P:Parameters)(j:Branch)(R:ℝ→ℂ)(u:ℝ):ℂ:=(ratio P j u:ℂ)*R u
def Uderiv(P:Parameters)(j:Branch)(R DR:ℝ→ℂ)(u:ℝ):ℂ:=
  (ratioD P j u:ℂ)*R u+(ratio P j u:ℂ)*DR u
theorem U_jet(P:Parameters)(j:Branch){R DR:ℝ→ℂ}{u:ℝ}(J:HasDerivAt R (DR u) u):
    HasDerivAt (Ufield P j R) (Uderiv P j R DR u) u:=
  ((ratio_jet P j u).ofReal_comp.fun_mul J)
theorem original_shape(P:Parameters)(hA:A P≤5/3)(j:Branch)(R:ℝ→ℂ){u:ℝ}(hu:u∈exterior):
    (lift P j u:ℂ)*Ufield P j R u=(Real.sqrt u:ℂ)*R u:=by
  unfold lift Ufield ratio
  push_cast
  have F:(factor P j u:ℂ)≠0:=ofReal_ne_zero.mpr (v_pos (c_nn P j) u).ne'
  field_simp [F,ofReal_ne_zero.mpr (shape_pos P hA j hu).ne']
theorem raw_EF_field(P:Parameters)(j:Branch)(q:ℂ)(R:ℝ→ℂ)(u:ℝ):
    EFfield P q (Ufield P j R) u=(ratio P j u:ℂ)*EFfield P q R u:=by
  unfold EFfield Ufield;ring
theorem raw_EF_deriv(P:Parameters)(j:Branch)(q:ℂ)(R DR:ℝ→ℂ)(u:ℝ):
    EFderiv P q (Ufield P j R) (Uderiv P j R DR) u=
      (ratioD P j u:ℂ)*EFfield P q R u+(ratio P j u:ℂ)*EFderiv P q R DR u:=by
  unfold EFderiv EFfield Ufield Uderiv;ring
theorem physical_RN_no_growth(P:Parameters)(hA:A P≤5/3)(j:Branch){q:ℂ}(hq:0<q.re)
    {R DR:ℝ→ℂ}{V0 Qh Dh:ℂ}
    (O:Original P j q (Ufield P j R) (Uderiv P j R DR))
    (F:Tendsto R (𝓝[>] 0) (𝓝 V0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (EFfield P q R) (𝓝[<] 1) (𝓝 Qh))
    (J:Tendsto (EFderiv P q R DR) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=by
  have L0:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L1:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A0:=ratio_limit P j L0
  have A1:=ratio_limit P j L1
  have B0:=ratioD_limit P j L0
  have B1:=ratioD_limit P j L1
  have U0:Tendsto (fun u=>Ufield P j R u) (𝓝[>] 0) (𝓝 ((ratio P j 0:ℂ)*V0)):=A0.mul F
  have Z:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp L0
  have U1:Tendsto (fun u:ℝ=>(u:ℂ)*Uderiv P j R DR u) (𝓝[>] 0) (𝓝 0):=by
    have E:=(Z.mul (B0.mul F)).add (A0.mul D)
    simp only [zero_mul,mul_zero,add_zero] at E
    apply E.congr
    intro u;unfold Uderiv;ring
  have Q1:Tendsto (EFfield P q (Ufield P j R)) (𝓝[<] 1) (𝓝 ((ratio P j 1:ℂ)*Qh)):=by
    apply (A1.mul Q).congr
    intro u;exact (raw_EF_field P j q R u).symm
  have J1:Tendsto (EFderiv P q (Ufield P j R) (Uderiv P j R DR)) (𝓝[<] 1)
      (𝓝 ((ratioD P j 1:ℂ)*Qh+(ratio P j 1:ℂ)*Dh)):=by
    apply ((B1.mul Q).add (A1.mul J)).congr
    intro u;exact (raw_EF_deriv P j q R DR u).symm
  have N:=no_growth_RN P hA j hq O U0 U1 Q1 J1
  intro u hu
  rw [←original_shape P hA j R hu]
  exact N u hu
#print axioms physical_RN_no_growth
end AdS5CFT4.Gauge.KICharged
