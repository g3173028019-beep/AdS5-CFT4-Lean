import AdS5CFT4.Gauge.SphereTensorStatic
/-! Actual finite-volume transverse tensor wave current on original
ingoing Schwarzschild-AdS5. The curvature eigenvalue contributes
8r to the radial equation but no imaginary part to the symplectic
flux. The low-frequency response continuation itself is separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open Real Complex Filter Set AdS5CFT4.Moduli.Global
open scoped Topology ComplexConjugate
def efMode(L H ω r:ℝ)(u v w:ℂ):ℂ:=
  (radialP L H r:ℂ)*w+
    ((r^3*FD L (mass L H) r+3*r^2*F L (mass L H) r:ℝ):ℂ)*v-
    2*I*(ω:ℂ)*(r:ℂ)^3*v-3*I*(ω:ℂ)*(r:ℂ)^2*u-8*(r:ℂ)*u
def momentum(L H ω:ℝ)(u v:ℝ→ℂ)(r:ℝ):ℂ:=
  (radialP L H r:ℂ)*v r-I*(ω:ℂ)*(r:ℂ)^3*u r
def flux(L H ω:ℝ)(u v:ℝ→ℂ)(r:ℝ):ℝ:=(conj (u r)*momentum L H ω u v r).im
theorem momentum_jet {L H ω r:ℝ}(hr:0<r){u v:ℝ→ℂ}{w:ℂ}
    (Du:HasDerivAt u (v r) r)(Dv:HasDerivAt v w r)
    (E:efMode L H ω r (u r) (v r) w=0):
    HasDerivAt (momentum L H ω u v) (8*(r:ℂ)*u r+I*(ω:ℂ)*(r:ℂ)^3*v r) r:=by
  have P:HasDerivAt (fun x:ℝ=>(radialP L H x:ℂ))
    ((r^3*FD L (mass L H) r+3*r^2*F L (mass L H) r:ℝ):ℂ) r:=(radialP_jet hr).ofReal_comp
  have R:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have K:=(((R.pow 3).const_mul (I*(ω:ℂ))).mul Du)
  apply ((P.mul Dv).sub K).congr_deriv
  unfold efMode at E
  push_cast at E ⊢
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq] at *
  linear_combination E
theorem flux_conserved {L H ω r:ℝ}(hr:0<r){u v:ℝ→ℂ}{w:ℂ}
    (Du:HasDerivAt u (v r) r)(Dv:HasDerivAt v w r)
    (E:efMode L H ω r (u r) (v r) w=0):HasDerivAt (flux L H ω u v) 0 r:=by
  have C:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r Du
  have M:=momentum_jet hr Du Dv E
  apply (imCLM.hasFDerivAt.comp_hasDerivAt r (C.fun_mul M)).congr_deriv
  change (conj (v r)*momentum L H ω u v r+conj (u r)*(8*(r:ℂ)*u r+
    I*(ω:ℂ)*(r:ℂ)^3*v r)).im=0
  unfold momentum
  generalize u r=x
  generalize v r=y
  generalize radialP L H r=p
  have rc : ((r:ℂ)^3).im=0 := by rw [←Complex.ofReal_pow]; rfl
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.natCast_re,Complex.natCast_im]
  norm_num [rc]
  ring
theorem horizon_data {L H:ℝ}(hl:0<L)(hp:0<H)(ω:ℝ)(u v:ℝ→ℂ):
    flux L H ω u v H= -ω*H^3*(Complex.normSq (u H)):=by
  have F0:F L (mass L H) H=0:=by unfold F mass;field_simp [hl.ne',hp.ne'] <;>ring
  unfold flux momentum radialP
  rw [F0,mul_zero,Complex.ofReal_zero,zero_mul,zero_sub]
  generalize u H=x
  have hr : ((H:ℂ)^3).re=H^3 := by rw [←Complex.ofReal_pow]; rfl
  simp [hr,Complex.normSq_apply,Complex.mul_im,Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.I_re,Complex.I_im]
  ring
theorem constant_inward_flux {L H:ℝ}(hl:0<L)(hp:0<H)(ω:ℝ)(u v w:ℝ→ℂ)
    (Du:∀r, H≤r → HasDerivAt u (v r) r)(Dv:∀r, H≤r → HasDerivAt v (w r) r)
    (E:∀r, H<r → efMode L H ω r (u r) (v r) (w r)=0):
    ∀r, H<r → flux L H ω u v r= -ω*H^3*(Complex.normSq (u H)):=by
  have D:DifferentiableOn ℝ (flux L H ω u v) (Ioi H):=
    fun r hr=>(flux_conserved (hp.trans hr) (Du r hr.le) (Dv r hr.le) (E r hr)).differentiableAt.differentiableWithinAt
  obtain ⟨a,A⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi H).isPreconnected D
    (fun r hr=>(flux_conserved (hp.trans hr) (Du r hr.le) (Dv r hr.le) (E r hr)).deriv)
  have C:ContinuousAt (flux L H ω u v) H:=by
    have P:ContinuousAt (fun r:ℝ=>(radialP L H r:ℂ)) H:=(radialP_jet hp).ofReal_comp.continuousAt
    have U:ContinuousAt u H:=(Du H le_rfl).continuousAt
    have V:ContinuousAt v H:=(Dv H le_rfl).continuousAt
    have R:ContinuousAt (fun r:ℝ=>(r:ℂ)) H:=Complex.continuous_ofReal.continuousAt
    have M:ContinuousAt (momentum L H ω u v) H:=(P.mul V).sub ((R.pow 3 |>.const_mul (I*(ω:ℂ))).mul U)
    exact Complex.continuous_im.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp U).mul M)
  have L1:Tendsto (flux L H ω u v) (𝓝[>] H) (𝓝 a):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi H)] with r hr
    exact (A r hr).symm
  have Z:flux L H ω u v H=a:=tendsto_nhds_unique C.continuousWithinAt.tendsto L1
  intro r hr
  rw [A r hr,←Z,horizon_data hl hp]
#print axioms momentum_jet
#print axioms flux_conserved
#print axioms constant_inward_flux
end AdS5CFT4.Gauge.SphereTensor
