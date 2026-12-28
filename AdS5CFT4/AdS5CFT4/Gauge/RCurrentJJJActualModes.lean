import AdS5CFT4.Gauge.RCurrentJJJFourier
/-! The amplitude fields used in the original Yang–Mills polynomial
are the actual coordinate jets of Fourier plane waves. This module
uses ordinary real coordinate HasDerivAt of the complex field entries,
including the second derivative of the pure gauge parameter. The
radial derivative is tied to an actual differentiable radial profile.
The total three-leg phase is really one by momentum conservation. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix
open scoped BigOperators

theorem actual_transverse_spatial_jet(p e:Vec)(v d:ℝ)(X:MatC)(x:Vec)
    (μ:Fin 4)(i:Ix)(a b:Fin 6):
    HasDerivAt (fun t=>phase p (step x μ t)*transAmp e v X i a b)
      (phase p x*transPart p e v d X μ.succ i a b) 0:=by
  refine Fin.cases ?_ (fun ν=>?_) i
  · simpa [transAmp,transPart] using hasDerivAt_const (0:ℝ) (0:ℂ)
  · change HasDerivAt (fun t=>phase p (step x μ t)*(((v*e ν:ℝ):ℂ)•X) a b)
      (phase p x*((((p μ*v*e ν:ℝ):ℂ)*Complex.I)•X) a b) 0
    apply ((actual_phase_jet p x μ).mul_const ((((v*e ν:ℝ):ℂ)•X) a b)).congr_deriv
    simp only [Matrix.smul_apply,smul_eq_mul]
    push_cast
    ring

theorem actual_transverse_radial_jet {v:ℝ→ℝ}{d z:ℝ}(h:HasDerivAt v d z)
    (p e:Vec)(X:MatC)(x:Vec)(i:Ix)(a b:Fin 6):
    HasDerivAt (fun w=>phase p x*transAmp e (v w) X i a b)
      (phase p x*transPart p e (v z) d X 0 i a b) z:=by
  refine Fin.cases ?_ (fun ν=>?_) i
  · simpa [transAmp,transPart] using hasDerivAt_const z (0:ℂ)
  · change HasDerivAt (fun w=>phase p x*((((v w*e ν:ℝ):ℂ)•X) a b))
      (phase p x*((((d*e ν:ℝ):ℂ)•X) a b)) z
    have H:=(((h.mul_const (e ν)).ofReal_comp).mul_const (X a b)).const_mul (phase p x)
    simpa only [Matrix.smul_apply,smul_eq_mul] using H

theorem actual_gauge_gradient(r x:Vec)(Z:MatC)(μ:Fin 4)(a b:Fin 6):
    HasDerivAt (fun t=>phase r (step x μ t)*Z a b)
      (phase r x*gaugeAmp r Z μ.succ a b) 0:=by
  apply ((actual_phase_jet r x μ).mul_const (Z a b)).congr_deriv
  change (r μ:ℂ)*Complex.I*phase r x*Z a b=
    phase r x*(((r μ:ℂ)*Complex.I)•Z) a b
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

theorem actual_gauge_second(r x:Vec)(Z:MatC)(μ:Fin 4)(i:Ix)(a b:Fin 6):
    HasDerivAt (fun t=>phase r (step x μ t)*gaugeAmp r Z i a b)
      (phase r x*gaugePart r Z μ.succ i a b) 0:=by
  refine Fin.cases ?_ (fun ν=>?_) i
  · simpa [gaugeAmp,gaugePart] using hasDerivAt_const (0:ℝ) (0:ℂ)
  · apply ((actual_phase_jet r x μ).mul_const (gaugeAmp r Z ν.succ a b)).congr_deriv
    change (r μ:ℂ)*Complex.I*phase r x*(((r ν:ℂ)*Complex.I)•Z) a b=
      phase r x*((((-r μ*r ν:ℝ):ℂ)•Z) a b)
    simp only [Matrix.smul_apply,smul_eq_mul]
    push_cast
    calc
      _=(Complex.I*Complex.I)*((r μ:ℂ)*(r ν:ℂ)*phase r x*Z a b):=by ring
      _=_:=by rw [Complex.I_mul_I];ring

theorem scaled_curl(c:ℂ)(P:Ix→Ix→MatC)(i j:Ix):
    linearCurl (fun a b=>c•P a b) i j=c•linearCurl P i j:=by simp [linearCurl,smul_sub]
theorem scaled_cross(c d:ℂ)(A B:Ix→MatC)(i j:Ix):
    cross (fun i=>c•A i) (fun i=>d•B i) i j=(c*d)•cross A B i j:=by
  unfold cross
  rw [bracket_smul,bracket_smul,mul_comm d c,smul_add]
theorem scaled_trace_pair(c d:ℂ)(X Y:MatC):((c•X)*(d•Y)).trace=c*d*(X*Y).trace:=by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [mul_comm d c]

/-- Full phase product of the actual gradient-leg/two-mode Fourier
coefficient. No integration over non-decaying boundary plane waves
is assumed: the selected coefficient is the conserved-momentum one. -/
theorem actual_phased_vertex(p q e f:Vec)(v vd w wd:ℝ)(Z X Y:MatC)(x:Vec)(i j:Ix):
    ((linearCurl (fun a b=>phase p x•transPart p e v vd X a b) i j)*
      (cross (fun a=>phase (incoming p q) x•gaugeAmp (incoming p q) Z a)
        (fun a=>phase q x•transAmp f w Y a) i j)).trace=
    (linearCurl (transPart p e v vd X) i j*
      cross (gaugeAmp (incoming p q) Z) (transAmp f w Y) i j).trace:=by
  rw [scaled_curl,scaled_cross,scaled_trace_pair]
  have E:phase p x*(phase (incoming p q) x*phase q x)=1:=by
    calc
      _=phase (incoming p q) x*phase p x*phase q x:=by ring
      _=1:=actual_phase_conservation p q x
  rw [E,one_mul]
#print axioms actual_transverse_spatial_jet
#print axioms actual_transverse_radial_jet
#print axioms actual_gauge_gradient
#print axioms actual_gauge_second
#print axioms actual_phased_vertex
end AdS5CFT4.Gauge.RCurrentJJJ
