import AdS5CFT4.Gauge.SphereTensorDynamicMomentum
/-! Actual differentiation of the integrated exterior solution.
The real radial transformation is retained through both the angular
weighted primitive and the frequency primitive. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open AdS5CFT4.Moduli.Global Real Complex Filter Set
open scoped Topology
theorem angular_at_radius(w:CSpace){H r:ℝ}(hp:0<H)(hr:H<r):
    angularWeight w (radialX H r)=profile w (zAt H r)/((H/r:ℝ):ℂ)^4:=by
  obtain ⟨A,B⟩:=radialX_inside hp hr
  have X:clip (radialX H r)=⟨radialX H r,⟨A.le,B.le⟩⟩:=projIcc_of_mem zero_le_one ⟨A.le,B.le⟩
  unfold angularWeight angularField
  rw [X]
  have E:(fromX ⟨radialX H r,⟨A.le,B.le⟩⟩:ℝ)=zAt H r:=by
    change sqrt (1-(1-H^2/r^2))=H/r
    rw [show 1-(1-H^2/r^2)= (H/r)^2 by ring,Real.sqrt_sq (div_nonneg hp.le (hp.trans hr).le)]
  rw [E]
  unfold radialX
  push_cast
  ring_nf
theorem original_divergence {L H r:ℝ}(hl:0<L)(hp:0<H)(hr:H<r)(h:8<H^2/L^2)(ω:ℝ)
    (hs:‖-I*(ω:ℂ)*H‖<1):
    HasDerivAt (fun r=>(radialP L H r:ℂ)*slopeR L H h ω r)
      (8*(r:ℂ)*harmonic L H h ω r +
        2*I*(ω:ℂ)*(r:ℂ)^3*slopeR L H h ω r +
        3*I*(ω:ℂ)*(r:ℂ)^2*harmonic L H h ω r) r:=by
  let w:=slope (H^2/L^2) h (-I*(ω:ℂ)*H)
  obtain ⟨A,B⟩:=radialX_inside hp hr
  obtain ⟨C,D⟩:=z_inside hp hr
  have J:=((angular_jet w A.le B).scomp r (radialX_jet (hp.trans hr))).const_mul (4*(H:ℂ)^2)
  have K:=((frequency_jet w C D.le).scomp r (z_jet (hp.trans hr))).const_mul (I*(ω:ℂ)*(H:ℂ)^3)
  have E:(fun r=>(radialP L H r:ℂ)*slopeR L H h ω r)=ᶠ[𝓝 r]
    (fun t=>4*(H:ℂ)^2*angularPrimitive w (radialX H t)+I*(ω:ℂ)*(H:ℂ)^3*frequencyPart w (zAt H t)):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact original_momentum hl hp ht h ω hs
  apply ((J.add K).congr_of_eventuallyEq E).congr_deriv
  rw [Complex.real_smul,Complex.real_smul,angular_at_radius _ hp hr]
  unfold harmonic slopeR radialXD zAt zD
  change _=8*(r:ℂ)*profile w (H/r)+2*I*(ω:ℂ)*(r:ℂ)^3*(w (clip (H/r))*((-H/r^2:ℝ):ℂ))+
    3*I*(ω:ℂ)*(r:ℂ)^2*profile w (H/r)
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hp.ne',Complex.ofReal_ne_zero.mpr (hp.trans hr).ne'] <;>ring
theorem slopeR_cont_horizon {L H:ℝ}(hp:0<H)(h:8<H^2/L^2)(ω:ℝ):
    ContinuousAt (slopeR L H h ω) H:=by
  have C:ContinuousAt (zAt H) H:=(z_jet hp).continuousAt
  have J:ContinuousAt (zD H) H:=by unfold zD;fun_prop (disch:=exact pow_ne_zero _ hp.ne')
  exact (((slope _ h _).continuous.comp clipC).continuousAt.comp C).mul (Complex.continuous_ofReal.continuousAt.comp J)
theorem harmonic_horizon {L H:ℝ}(hp:0<H)(h:8<H^2/L^2)(ω:ℝ):harmonic L H h ω H=1:=by
  unfold harmonic zAt profile
  rw [div_self hp.ne',intervalIntegral.integral_same,sub_zero]
theorem source_limit (L H:ℝ)(h:8<H^2/L^2)(ω:ℝ):
    Tendsto (harmonic L H h ω) atTop (𝓝 (profile (slope _ h (-I*(ω:ℂ)*H)) 0)):=by
  have C:Tendsto (zAt H) atTop (𝓝 0):=by
    change Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul H)
  exact (profile_cont _).continuousAt.tendsto.comp C
#print axioms original_divergence
#print axioms harmonic_horizon
#print axioms source_limit
end AdS5CFT4.Gauge.SphereTensor.Dynamic
