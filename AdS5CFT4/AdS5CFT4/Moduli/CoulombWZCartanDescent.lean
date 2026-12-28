import AdS5CFT4.Moduli.CoulombWZEuler

/-! Selected symmetrized Abelian Cartan Chern–Simons primitive of the
Euler polynomial and its actual linear source-gauge variation. The
cutoff angular form is invariant under simultaneous compensating
angle/source shifts. Ordinary exterior calculus product/closure
rules for the higher forms remain explicit inputs; no all-bundle or
non-Abelian gauged WZ construction is claimed. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWZ.Angular
open Real ExteriorAlgebra
open scoped BigOperators

def extSource(amp:Fin 3→ℝ)(z:Chart)(i:Fin 3):Chart:=
    fun j=>amp i*z (sx i)*covector (tx i) j
def gaugeParameter(e:Fin 3→ℝ)(z:Chart)(i:Fin 3):ℝ:=e i*z (sx i)
def gaugeGradient(e:Fin 3→ℝ)(i:Fin 3):Chart:=fun j=>e i*covector (sx i) j

theorem actual_gauge_grad(e:Fin 3→ℝ)(z:Chart)(i:Fin 3)(j:Ix):
    HasDerivAt (fun t=>gaugeParameter e (Function.update z j t) i) (gaugeGradient e i j) (z j):=
  (coordinate_jet z j (sx i)).const_mul (e i)

theorem compensated_angle_source(e amp:Fin 3→ℝ)(z:Chart)(i:Fin 3)(j:Ix):
    covector (angle i) j-gaugeGradient e i j+
      (extSource amp z i j+gaugeGradient e i j)=cov amp i z j:=by
  unfold cov extSource
  ring

def csForm(amp:Fin 3→ℝ)(B:Fin 3→Form):Form:=
    (1/3:ℝ) • (B 0*curvatureForm amp 1*curvatureForm amp 2+
      curvatureForm amp 0*B 1*curvatureForm amp 2+
      curvatureForm amp 0*curvatureForm amp 1*B 2)

def csProductRuleDerivative(amp:Fin 3→ℝ):Form:=
    (1/3:ℝ) • (curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2+
      curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2+
      curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2)

theorem cs_derivative(amp:Fin 3→ℝ):
    csProductRuleDerivative amp=curvatureForm amp 0*curvatureForm amp 1*curvatureForm amp 2:=by
  unfold csProductRuleDerivative
  module

theorem closed_combined_derivative(amp:Fin 3→ℝ)(z:Chart):
    productRuleDerivative amp z-csProductRuleDerivative amp=0:=by
  rw [selected_Euler,cs_derivative,sub_self]

theorem cs_source_variation(amp e:Fin 3→ℝ)(z:Chart):
    csForm amp (fun i=>oneForm (extSource amp z i)+oneForm (gaugeGradient e i))-
    csForm amp (fun i=>oneForm (extSource amp z i))=
    csForm amp (fun i=>oneForm (gaugeGradient e i)):=by
  unfold csForm
  simp only [add_mul,mul_add,smul_add]
  abel

def consistentCartanCoefficient(N:ℕ):ℝ:=
  (2*π*(N:ℝ))/verticalIntegral/3

theorem actual_coeff (N:ℕ):consistentCartanCoefficient N=(N:ℝ)/(12*π^2):=by
  rw [consistentCartanCoefficient,actual_vertical_normalization]
  field_simp [pi_ne_zero] <;>ring

theorem selected_Cartan_anomaly (N:ℕ)(hp:0<N):
    consistentCartanCoefficient N=UVR N-IRR N:=by
  rw [actual_coeff,separated_color_anomaly hp]
  unfold AdS5CFT4.Protected.Cartan.weylUnit
  ring

theorem selected_Cartan_WZ_coefficient {gs α h C r:ℝ}(gp:0<gs)(ap:0<α)(rp:0<r)
    (N:ℕ)(hp:0<N)(q:magneticFiveFlux gs h C r=(2*π)^4*α^2*N):
    2*π*angularWZLevel gs α h C r/verticalIntegral/3=UVR N-IRR N:=by
  rw [level_integral gp ap rp N q,←consistentCartanCoefficient,selected_Cartan_anomaly N hp]

#print axioms actual_gauge_grad
#print axioms compensated_angle_source
#print axioms closed_combined_derivative
#print axioms cs_source_variation
#print axioms actual_coeff
#print axioms selected_Cartan_WZ_coefficient
end AdS5CFT4.Moduli.CoulombWZ.Angular
