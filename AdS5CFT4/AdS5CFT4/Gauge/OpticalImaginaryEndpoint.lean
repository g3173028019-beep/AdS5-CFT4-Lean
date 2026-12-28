import AdS5CFT4.Gauge.OpticalImaginaryResidue
noncomputable section
namespace AdS5CFT4.Gauge.OpticalEndpoint
open Real Complex Set Filter AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][NormedSpace ℝ E][IsScalarTower ℝ ℂ E]

theorem imaginary_residue_endpoint_zero(P:End E)(Idem:∀v:E,P (P v)=P v){c:ℂ}(hc:c.re=0){K d:ℝ}(kp:0≤K)(dp:0<d)
    {B:ℝ→End E}{v:ℝ→E}(BJ:∀x∈Ioo 0 d,‖B x‖≤K)
    (J:∀x∈Ioo 0 d,HasDerivAt v ((c/(x:ℂ)) • P (v x)+B x (v x)) x)
    (L:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∃ε>0,ε≤d∧∀x∈Ioo 0 ε,v x=0:=by
  let w(x:ℝ):E:=phaseMap P (-c) x (v x)
  let C:ℝ:=1+2*‖P‖
  have Cp:0≤C:=by unfold C;positivity
  have Hc:(-c).re=0:=by simp [hc]
  have W:Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have N:=L.norm.const_mul C
    simp only [norm_zero,mul_zero] at N
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall fun x=>phase_map_norm P Hc x (v x)) N
  have D(x:ℝ)(hx:x∈Ioo 0 d):HasDerivAt w (phaseMap P (-c) x (B x (v x))) x:=phase_cancel_jet P Idem c hx.1 (J x hx)
  have T(x:ℝ)(hx:x∈Ioo 0 d):‖deriv w x‖≤(C*K*C)*‖w x‖:=by
    rw [(D x hx).deriv]
    have V:‖v x‖≤C*‖w x‖:=by
      calc
        _=‖phaseMap P c x (w x)‖:=congrArg (fun z:E=>‖z‖) (phase_map_inverse P Idem c x (v x)).symm
        _≤_:=phase_map_norm P hc x (w x)
    calc
      _≤C*‖B x (v x)‖:=phase_map_norm P Hc x (B x (v x))
      _≤C*(‖B x‖*‖v x‖):=mul_le_mul_of_nonneg_left ((B x).le_opNorm (v x)) Cp
      _≤C*(K*‖v x‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (BJ x hx) (norm_nonneg _)) Cp
      _≤C*(K*(C*‖w x‖)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V kp) Cp
      _=_:=by ring
  obtain ⟨ε,ep,ed,H⟩:=bounded_endpoint_zero (K:=C*K*C) (by positivity) dp (fun x hx=>(D x hx).differentiableAt) T W
  refine ⟨ε,ep,ed,?_⟩
  intro x hx
  have V:phaseMap P c x (w x)=v x:=phase_map_inverse P Idem c x (v x)
  rw [H x hx] at V
  simpa [phaseMap] using V.symm
#print axioms imaginary_residue_endpoint_zero
end AdS5CFT4.Gauge.OpticalEndpoint
