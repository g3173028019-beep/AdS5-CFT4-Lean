import AdS5CFT4.Perturbative.RNSCriticalMatterGhost
import AdS5CFT4.Perturbative.NarainLaurentResidue

/-! Actual Virasoro contour weights. For the radial-ordered
mode commutator the Cauchy extraction of a fourth-order
pole is the third derivative divided by 3!. Use the true
complex derivatives and outer-circle residue, not a set
central cocycle. Local OPE/radial quantization is the physics
prescription, and these are its measured scalar contour
coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.RNS
open Complex MeasureTheory AdS5CFT4.Perturbative.Narain

def modeD1(m:ℤ)(z:ℂ):ℂ:=((m:ℂ)+1)*z^m
def modeD2(m:ℤ)(z:ℂ):ℂ:=((m:ℂ)+1)*(m:ℂ)*z^(m-1)
def modeD3(m:ℤ)(z:ℂ):ℂ:=((m:ℂ)+1)*(m:ℂ)*((m:ℂ)-1)*z^(m-2)

theorem mode_first(m:ℤ){z:ℂ}(hz:z≠0):
    HasDerivAt (fun x:ℂ=>x^(m+1)) (modeD1 m z) z:=by
  simpa [modeD1] using (hasDerivAt_zpow (m+1) z (Or.inl hz))

theorem mode_second(m:ℤ){z:ℂ}(hz:z≠0):
    HasDerivAt (modeD1 m) (modeD2 m z) z:=by
  convert (hasDerivAt_zpow m z (Or.inl hz)).const_mul ((m:ℂ)+1) using 1
  · rfl
  · unfold modeD2
    ring

theorem mode_third(m:ℤ){z:ℂ}(hz:z≠0):
    HasDerivAt (modeD2 m) (modeD3 m z) z:=by
  convert (hasDerivAt_zpow (m-1) z (Or.inl hz)).const_mul (((m:ℂ)+1)*(m:ℂ)) using 1
  · rfl
  · unfold modeD3
    rw [show m-1-1=m-2 by omega]
    push_cast
    ring

def virCentralResidue(c:ℂ)(m n:ℤ):ℂ:=
  (∫θ in (0:ℝ)..2*Real.pi,
    c/12*unitLoop θ^(n+1)*deriv (modeD2 m) (unitLoop θ)*unitLoop θ)/(2*Real.pi)

theorem measured_vir_central(c:ℂ)(m n:ℤ):
    virCentralResidue c m n=c*((m:ℂ)^3-(m:ℂ))/12*(if m+n=0 then 1 else 0):=by
  have E(θ:ℝ):unitLoop θ^(n+1)*unitLoop θ^(m-2)*unitLoop θ=
      cexp (I*((m+n:ℤ):ℂ)*(θ:ℂ)):=by
    have Q:unitLoop θ^(n+1)*unitLoop θ^(m-2)*unitLoop θ=unitLoop θ^(m+n):=by
      calc
        _=unitLoop θ^((n+1)+(m-2))*unitLoop θ:=by
          rw [zpow_add₀ (unitLoop_ne θ) (n+1) (m-2)]
        _=unitLoop θ^((n+1)+(m-2)+1):=by
          rw [zpow_add₀ (unitLoop_ne θ) ((n+1)+(m-2)) 1,zpow_one]
        _=_:=by congr 1;omega
    rw [Q]
    unfold unitLoop
    rw [←Complex.exp_intCast_mul]
    congr 1
    ring
  have H(θ:ℝ):c/12*unitLoop θ^(n+1)*deriv (modeD2 m) (unitLoop θ)*unitLoop θ=
      (c*((m:ℂ)^3-(m:ℂ))/12)*cexp (I*((m+n:ℤ):ℂ)*(θ:ℂ)):=by
    rw [(mode_third m (unitLoop_ne θ)).deriv,←E]
    unfold modeD3
    ring
  unfold virCentralResidue
  simp_rw [H,intervalIntegral.integral_const_mul]
  rw [mul_div_assoc,←angleResidue,measured_residue]

theorem critical_central_zero(m n:ℤ):virCentralResidue 0 m n=0:=by
  simp [measured_vir_central]

/-- At the matter/ghost physical dimension, these actual mode
central coefficients are opposite, not separately absent. -/
theorem critical_matter_ghost_modes(m n:ℤ):
    virCentralResidue 15 m n + virCentralResidue (-26) m n+
      virCentralResidue 11 m n=0:=by
  simp only [measured_vir_central]
  ring

#print axioms mode_third
#print axioms measured_vir_central
#print axioms critical_matter_ghost_modes
end AdS5CFT4.Perturbative.RNS
