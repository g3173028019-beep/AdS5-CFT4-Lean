import AdS5CFT4.Gauge.KIChargedScalarFullStability
import AdS5CFT4.Gauge.KIChargedScalarPhysicalBoundary
/-! Both original physical source/regularity endpoints transfer
through the further smooth S-shape Q^(-α). No uniformity in the
extremal limit is claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Complex Filter Set
open scoped Topology
def ratio(P:Parameters)(j:Branch)(u:ℝ):ℝ:=KICharged.ratio P j u/multiplier P j u
def ratioD(P:Parameters)(j:Branch)(u:ℝ):ℝ:=
  KICharged.ratioD P j u/multiplier P j u-ratio P j u*corr P j u
theorem ratio_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:0≤u)(hu':u≤1):
    HasDerivAt (ratio P j) (ratioD P j u) u:=by
  apply ((KICharged.ratio_jet P j u).div (mult_jet P hA j hu hu')
    (multiplier_pos P j u).ne').congr_deriv
  unfold ratioD ratio
  field_simp [(multiplier_pos P j u).ne'] <;>ring
theorem ratio_limit(P:Parameters)(hA:A P<2)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u))
    (hu:0≤u)(hu':u≤1):
    Tendsto (fun s=>(ratio P j s:ℂ)) l (𝓝 (ratio P j u:ℂ)):=by
  have E:=(KICharged.ratio_limit P j h).div
    (mult_limit P hA j h hu hu') (ofReal_ne_zero.mpr (multiplier_pos P j u).ne')
  convert E using 1 <;>simp [ratio] <;>funext s <;>rfl
theorem corr_limit(P:Parameters)(hA:A P<2)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u))
    (hu:0≤u)(hu':u≤1):
    Tendsto (fun s=>(corr P j s:ℂ)) l (𝓝 (corr P j u:ℂ)):=by
  cases j
  · have N:denU P u≠0:=by
      unfold denU den
      have Q0:=Qpos P hA hu hu'
      unfold Q at Q0
      have D:0<1+P.m:=by have hm:=P.hm;positivity
      rw [show (u^2)^2=u^4 by ring]
      exact (mul_pos D Q0).ne'
    have X:ContinuousAt (extra P) u:=by
      unfold extra
      apply ContinuousAt.div
      · exact (continuous_const.mul (continuous_id.pow 3)).continuousAt
      · exact (denU_jet P u).continuousAt
      · exact N
    have E:=Complex.continuous_ofReal.continuousAt.comp X
    simpa [Function.comp_def,corr] using E.tendsto.comp h
  · simp only [corr,ofReal_zero]
    exact tendsto_const_nhds
theorem ratioD_limit(P:Parameters)(hA:A P<2)(j:Branch){l:Filter ℝ}{u:ℝ}(h:Tendsto id l (𝓝 u))
    (hu:0≤u)(hu':u≤1):
    Tendsto (fun s=>(ratioD P j s:ℂ)) l (𝓝 (ratioD P j u:ℂ)):=by
  simpa [ratioD] using (((KICharged.ratioD_limit P j h).div
    (mult_limit P hA j h hu hu') (ofReal_ne_zero.mpr (multiplier_pos P j u).ne')).sub
    ((ratio_limit P hA j h hu hu').mul (corr_limit P hA j h hu hu')))
def Ufield(P:Parameters)(j:Branch)(R:ℝ→ℂ)(u:ℝ):ℂ:=(ratio P j u:ℂ)*R u
def Uderiv(P:Parameters)(j:Branch)(R DR:ℝ→ℂ)(u:ℝ):ℂ:=
  (ratioD P j u:ℂ)*R u+(ratio P j u:ℂ)*DR u
theorem U_jet(P:Parameters)(hA:A P<2)(j:Branch){R DR:ℝ→ℂ}{u:ℝ}(hu:u∈exterior)(J:HasDerivAt R (DR u) u):
    HasDerivAt (Ufield P j R) (Uderiv P j R DR u) u:=
  ((ratio_jet P hA j hu.1.le hu.2.le).ofReal_comp.fun_mul J)
theorem original_shape(P:Parameters)(hA:A P<2)(j:Branch)(R:ℝ→ℂ){u:ℝ}(hu:u∈exterior):
    (lift P j u:ℂ)*Ufield P j R u=(Real.sqrt u:ℂ)*R u:=by
  unfold lift KICharged.lift Ufield ratio KICharged.ratio
  push_cast
  have F:(factor P j u:ℂ)≠0:=ofReal_ne_zero.mpr (v_pos (c_nn P j) u).ne'
  field_simp [F,ofReal_ne_zero.mpr (shape_pos P hA j hu).ne',ofReal_ne_zero.mpr (multiplier_pos P j u).ne']
theorem raw_EF_field(P:Parameters)(j:Branch)(q:ℂ)(R:ℝ→ℂ)(u:ℝ):
    EFfield P q (Ufield P j R) u=(ratio P j u:ℂ)*EFfield P q R u:=by
  unfold EFfield Ufield;ring
theorem raw_EF_deriv(P:Parameters)(j:Branch)(q:ℂ)(R DR:ℝ→ℂ)(u:ℝ):
    EFderiv P q (Ufield P j R) (Uderiv P j R DR) u=
      (ratioD P j u:ℂ)*EFfield P q R u+(ratio P j u:ℂ)*EFderiv P q R DR u:=by
  unfold EFderiv EFfield Ufield Uderiv;ring
theorem physical_RN_no_growth(P:Parameters)(hA:A P<2)(j:Branch){q:ℂ}(hq:0<q.re)
    {R DR:ℝ→ℂ}{V0 Qh Dh:ℂ}
    (O:Original P j q (Ufield P j R) (Uderiv P j R DR))
    (F:Tendsto R (𝓝[>] 0) (𝓝 V0))
    (D:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] 0) (𝓝 0))
    (Q:Tendsto (EFfield P q R) (𝓝[<] 1) (𝓝 Qh))
    (J:Tendsto (EFderiv P q R DR) (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=by
  have L0:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L1:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A0:=ratio_limit P hA j L0 (by norm_num) (by norm_num)
  have A1:=ratio_limit P hA j L1 (by norm_num) (by norm_num)
  have B0:=ratioD_limit P hA j L0 (by norm_num) (by norm_num)
  have B1:=ratioD_limit P hA j L1 (by norm_num) (by norm_num)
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
end AdS5CFT4.Gauge.KICharged.Full
