import AdS5CFT4.Gauge.KIChargedScalarFullRaw
/-! Static mode exclusion expressed in the original raw radial
field. This includes the same physical no-log UV condition and
ordinary finite horizon value/first jet. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Complex Filter Set
open scoped Topology
theorem raw_RN_no_static(P:Parameters)(hA:A P<2)(j:Branch)
    {R DR:ℝ→ℂ}{V0 Qh Dh:ℂ}
    (D:∀u∈exterior,HasDerivAt R (DR u) u)
    (F:∀u∈exterior,DifferentiableAt ℝ DR u)
    (E:∀u∈exterior,raw P j 0 u (R u) (DR u) (deriv DR u)=0)
    (UV:Tendsto R (𝓝[>] 0) (𝓝 V0))
    (UVd:Tendsto (fun u:ℝ=>(u:ℂ)*DR u) (𝓝[>] 0) (𝓝 0))
    (IR:Tendsto R (𝓝[<] 1) (𝓝 Qh))
    (IRd:Tendsto DR (𝓝[<] 1) (𝓝 Dh)):
    ∀u∈exterior,(Real.sqrt u:ℂ)*R u=0:=by
  have O:=raw_to_original P hA j 0 D F E
  have L0:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have L1:Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A0:=ratio_limit P hA j L0 (by norm_num) (by norm_num)
  have A1:=ratio_limit P hA j L1 (by norm_num) (by norm_num)
  have B0:=ratioD_limit P hA j L0 (by norm_num) (by norm_num)
  have B1:=ratioD_limit P hA j L1 (by norm_num) (by norm_num)
  have U0:Tendsto (Ufield P j R) (𝓝[>] 0) (𝓝 ((ratio P j 0:ℂ)*V0)):=A0.mul UV
  have Z:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp L0
  have U1:Tendsto (fun u:ℝ=>(u:ℂ)*Uderiv P j R DR u) (𝓝[>] 0) (𝓝 0):=by
    have H:=(Z.mul (B0.mul UV)).add (A0.mul UVd)
    simp only [zero_mul,mul_zero,add_zero] at H
    apply H.congr
    intro u;unfold Uderiv;ring
  have Q1:Tendsto (Ufield P j R) (𝓝[<] 1) (𝓝 ((ratio P j 1:ℂ)*Qh)):=A1.mul IR
  have J1:Tendsto (Uderiv P j R DR) (𝓝[<] 1)
      (𝓝 ((ratioD P j 1:ℂ)*Qh+(ratio P j 1:ℂ)*Dh)):= (B1.mul IR).add (A1.mul IRd)
  have N:=no_static_RN P hA j O U0 U1 Q1 J1
  intro u hu
  rw [←original_shape P hA j R hu]
  exact N u hu
#print axioms raw_RN_no_static
end AdS5CFT4.Gauge.KICharged.Full
