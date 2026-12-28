import AdS5CFT4.Gauge.KerrExtremeFixedJ
/-! Genuine fixed-J tangent through the exact algebraic curve.
Differentiability follows from the positive discriminant, and the
computed derivative follows by differentiating the actual conserved
quantity, rather than treating horizon radius and rotation as
independent when reading the temperature slope. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrExtreme
open Real Filter Set
open scoped Topology
def BD(u:ℝ):ℝ:=6*u^2*(1+u)^2+4*u^3*(1+u)
def CD(u:ℝ):ℝ:=12*u^2*(1+u)^3+12*u^3*(1+u)^2
theorem B_jet(u:ℝ):HasDerivAt B (BD u) u:=by
  have A:=hasDerivAt_pow 3 u
  have J:=((hasDerivAt_id' u).const_add 1).pow 2
  convert ((A.mul J).const_mul 2) using 1
  · funext x; simp [B,Pi.mul_apply,Pi.pow_apply];ring
  · simp only [Pi.mul_apply,Pi.pow_apply,add_comm u]
    unfold BD
    norm_num
    ring
theorem C_jet(u:ℝ):HasDerivAt chargeC (CD u) u:=by
  have A:=hasDerivAt_pow 3 u
  have J:=((hasDerivAt_id' u).const_add 1).pow 3
  convert ((A.mul J).const_mul 4) using 1
  · funext x; simp [chargeC,Pi.mul_apply,Pi.pow_apply];ring
  · simp only [Pi.mul_apply,Pi.pow_apply,add_comm u]
    unfold CD
    norm_num
    ring
def hD(u0:ℝ):ℝ:=(3*u0+1)/(u0*(u0+1))
theorem h_jet {u0:ℝ}(h0:0<u0):HasDerivAt (hAt u0) (hD u0) u0:=by
  have D:HasDerivAt (disc u0) (2*B u0*BD u0+4*jSq u0*CD u0) u0:=by
    convert (((B_jet u0).pow 2).add ((C_jet u0).const_mul (4*jSq u0))) using 1
    · rfl
    · norm_num <;> ring
  have E:=(((D.sqrt (disc_pos h0 h0).ne').sub (B_jet u0)).div_const (2*jSq u0))
  have F:HasDerivAt (hAt u0) (deriv (hAt u0) u0) u0:=by
    have H:DifferentiableAt ℝ (hAt u0) u0:=E.differentiableAt
    exact H.hasDerivAt
  have Q:=((((F.pow 2).const_mul (jSq u0)).add ((B_jet u0).mul F)).sub (C_jet u0))
  have K:(fun t=>jSq u0*hAt u0 t^2+B t*hAt u0 t-chargeC t)=ᶠ[𝓝 u0](fun _=>0):=by
    filter_upwards [Ioi_mem_nhds h0] with t ht
    rw [h_eq h0 ht,sub_self]
  have H:=Q.congr_of_eventuallyEq K.symm
  have Z:=H.deriv
  rw [deriv_const] at Z
  simp only [Pi.pow_apply,Pi.mul_apply,h_at_extreme h0] at Z
  norm_num at Z
  apply F.congr_deriv
  have P:0<2*jSq u0+B u0:=by positivity [jSq_pos h0,B_pos h0]
  apply mul_left_cancel₀ P.ne'
  calc
    _= CD u0-BD u0:=by linarith
    _=_:=by unfold CD BD jSq B hD;field_simp [h0.ne',show u0+1≠0 by positivity];ring
theorem hD_positive {u0:ℝ}(h0:0<u0):0<hD u0:=by unfold hD;positivity
theorem local_hot_branch {u0:ℝ}(h0:0<u0):
    ∀ᶠ u in 𝓝[>] u0,1<hAt u0 u:=by
  have D:=h_jet h0
  have S:=D.tendsto_slope
  have E:∀ᶠ u in 𝓝[>] u0,0<(hAt u0 u-hAt u0 u0)/(u-u0):=by
    have T:=S.mono_left (nhdsWithin_mono _ (show Ioi u0⊆({u0}:Set ℝ)ᶜ from fun x hx=>ne_of_gt hx))
    have Z:=T.eventually_const_lt (hD_positive h0)
    simpa [slope_def_field] using Z
  filter_upwards [E,self_mem_nhdsWithin (s:=Ioi u0)] with u hu U
  rw [h_at_extreme h0] at hu
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr U)).1 hu)
#print axioms h_jet
#print axioms local_hot_branch
end AdS5CFT4.Gauge.KerrExtreme
