import AdS5CFT4.Perturbative.RNSVirasoroModes

/-! The noncentral part of the stress mode bracket is an
actual integration by parts on the outer circle. A scalar
matrix-element probe f(θ)=T(exp iθ) and its continuous
derivative are taken around the regular annulus. These
analytic assumptions do not assert the existence of a full
interacting RNS or RR-background Hilbert space. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Complex MeasureTheory

def modePhase(k:ℤ)(θ:ℝ):ℂ:=cexp (I*(k:ℂ)*(θ:ℂ))
def angleMode(k:ℤ)(f:ℝ→ℂ):ℂ:=
  (∫θ in (0:ℝ)..2*Real.pi,modePhase k θ*f θ)/(2*Real.pi)

theorem phase_derivative(k:ℤ)(θ:ℝ):
    HasDerivAt (modePhase k) (I*(k:ℂ)*modePhase k θ) θ:=by
  have A:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 θ:=by
    have E:HasDerivAt (⇑Complex.ofRealCLM) 1 θ:=by
      simpa using (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt θ (hasDerivAt_id θ)
    convert E using 1
    funext x; simp [Complex.ofRealCLM_apply]
  convert ((A.const_mul (I*(k:ℂ))).cexp) using 1
  all_goals first | rfl | (funext x; rfl) | (unfold modePhase; ring)

theorem phase_endpoint(k:ℤ):modePhase k (2*Real.pi)=modePhase k 0:=by
  unfold modePhase
  push_cast
  rw [show I*(k:ℂ)*(2*Real.pi:ℂ)=(k:ℂ)*(2*Real.pi*I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem angle_IBP(k:ℤ)(f g:ℝ→ℂ)(h:∀θ,HasDerivAt f (g θ) θ)
    (hg:Continuous g)(he:f (2*Real.pi)=f 0):
    angleMode k g= -I*(k:ℂ)*angleMode k f:=by
  have hf:Continuous f:=continuous_iff_continuousAt.mpr (fun θ=>(h θ).continuousAt)
  have hp:Continuous (modePhase k):=continuous_iff_continuousAt.mpr
    (fun θ=>(phase_derivative k θ).continuousAt)
  let u:ℝ→ℂ:=fun θ=>I*(k:ℂ)*(modePhase k θ*f θ)
  let v:ℝ→ℂ:=fun θ=>modePhase k θ*g θ
  have hu:Continuous u:=continuous_const.mul (hp.mul hf)
  have hv:Continuous v:=hp.mul hg
  have D(θ:ℝ):HasDerivAt (fun θ=>modePhase k θ*f θ) (u θ+v θ) θ:=by
    convert (phase_derivative k θ).mul (h θ) using 1
    dsimp [u,v]
    ring
  have Z:(∫θ in (0:ℝ)..2*Real.pi,u θ+v θ)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>D θ)
      ((hu.add hv).intervalIntegrable _ _),phase_endpoint,he,sub_self]
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)] at Z
  dsimp [u,v] at Z
  rw [intervalIntegral.integral_const_mul] at Z
  unfold angleMode
  have E:(∫θ in (0:ℝ)..2*Real.pi,modePhase k θ*g θ)=
      -I*(k:ℂ)*(∫θ in (0:ℝ)..2*Real.pi,modePhase k θ*f θ):=by
    linear_combination Z
  rw [E]
  ring

def stressMode(m:ℤ)(f:ℝ→ℂ):ℂ:=angleMode (m+2) f

def measuredNoncentral(m n:ℤ)(f g:ℝ→ℂ):ℂ:=
    2*((m:ℂ)+1)*stressMode (m+n) f+I⁻¹*angleMode (m+n+2) g

theorem actual_noncentral(m n:ℤ)(f g:ℝ→ℂ)
    (h:∀θ,HasDerivAt f (g θ) θ)(hg:Continuous g)(he:f (2*Real.pi)=f 0):
    measuredNoncentral m n f g=((m:ℂ)-(n:ℂ))*stressMode (m+n) f:=by
  unfold measuredNoncentral
  rw [angle_IBP _ f g h hg he]
  unfold stressMode
  push_cast
  field_simp [I_ne_zero] <;>ring

theorem actual_mode_bracket(c:ℂ)(m n:ℤ)(f g:ℝ→ℂ)
    (h:∀θ,HasDerivAt f (g θ) θ)(hg:Continuous g)(he:f (2*Real.pi)=f 0):
    measuredNoncentral m n f g+virCentralResidue c m n=
      ((m:ℂ)-(n:ℂ))*stressMode (m+n) f+
      c*((m:ℂ)^3-(m:ℂ))/12*(if m+n=0 then 1 else 0):=by
  rw [actual_noncentral m n f g h hg he,measured_vir_central]

#print axioms angle_IBP
#print axioms actual_mode_bracket
end AdS5CFT4.Perturbative.RNS
