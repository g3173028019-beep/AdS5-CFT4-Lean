import AdS5CFT4.Gauge.TwistedIRRicci
import AdS5CFT4.Gauge.TwistedIRFlux
import AdS5CFT4.Gauge.TwistedIRLinear
/-! Binding to the original five-dimensional STU trace-reversed
Einstein inner block and actual projected log-scalar equations.
The background has fixed F_i=-L a_i dx dy/y², not fixed physical
magnetic strength. For radial sigma fields the inner scalar
stress derivative vanishes identically. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Real Matrix Finset
open scoped BigOperators
def inner00 : Ix:=.inr 0
def originalInnerResidual(L:ℝ)(A U:ℝ→ℝ)(x:ℝ→LogX)(r y:ℝ):ℝ:=
    ricci (areaScale L) A U r y inner00 inner00/metric (areaScale L) A U r y inner00 inner00-
    V5 L (x r)/3-
    ∑i:Fin 3,exp (-2*x r i)*stress (areaScale L) A U r y L (twist i) inner00 inner00/
        metric (areaScale L) A U r y inner00 inner00
def originalScalarForce(L:ℝ)(A U:ℝ→ℝ)(x:ℝ→LogX)(r y:ℝ)(i:Fin 3):ℝ:=
    4/L^2*exp (-x r i)-exp (-2*x r i)*fSq (areaScale L) A U r y L (twist i)/2
def originalScalarResidual(L:ℝ)(A U:ℝ→ℝ)(x:ℝ→LogX)(r y:ℝ)(i:Fin 3):ℝ:=
    laplacian (areaScale L) A U (fun t=>x t i) r y-
      (originalScalarForce L A U x r y i-(∑j:Fin 3,originalScalarForce L A U x r y j)/3)
theorem equal_area_pos {L:ℝ}(hl:0<L):0<areaScale L:=by unfold areaScale;positivity
theorem actual_mag_factor {L:ℝ}(hl:0<L)(U:ℝ)(i:Fin 3):
    (L*twist i/area (areaScale L) U)^2=exp (-4*U)/L^2:=by
  unfold twist areaScale area
  rw [show -4*U= -(4*U) by ring,exp_neg,show exp (4*U)=exp (2*U)^2 by rw [pow_two,←exp_add];apply congrArg exp;ring]
  field_simp [hl.ne',exp_ne_zero] <;>ring
theorem actual_inner_binding {L r y:ℝ}{A U Ad Ud:ℝ→ℝ}{ddA ddU:ℝ}(hl:0<L)(hy:0<y)(x:ℝ→LogX)
    (da:∀r,HasDerivAt A (Ad r) r)(du:∀r,HasDerivAt U (Ud r) r)
    (dda:HasDerivAt Ad ddA r)(ddu:HasDerivAt Ud ddU r):
    originalInnerResidual L A U x r y=
      -1/area (areaScale L) (U r)-ddU-2*Ad r*Ud r-2*Ud r^2-innerForce L (U r) (x r):=by
  have W:=equal_area_pos hl
  have P:0<hg (area (areaScale L) (U r)) y 0 0:=by simp [hg];positivity [area_pos W (U r)]
  unfold originalInnerResidual inner00
  rw [actual_inner_ricci W hy da du dda ddu]
  simp_rw [actual_stress W hy,matter,metric]
  have E(i:Fin 3):exp (-2*x r i)*((L*twist i/area (areaScale L) (U r))^2/3*
      hg (area (areaScale L) (U r)) y 0 0)/hg (area (areaScale L) (U r)) y 0 0=
      exp (-4*(U r)-2*x r i)/(3*L^2):=by
    rw [actual_mag_factor hl,sub_eq_add_neg,exp_add]
    field_simp [P.ne',hl.ne'] <;>ring
  simp_rw [E]
  unfold V5 innerForce
  rw [←Finset.sum_div,mul_div_cancel_left₀ _ P.ne']
  ring
theorem actual_scalar_force_binding {L r y:ℝ}(hl:0<L)(hy:0<y)(A U:ℝ→ℝ)(x:ℝ→LogX)(i:Fin 3):
    originalScalarForce L A U x r y i=scalarForce L (U r) (x r) i:=by
  unfold originalScalarForce scalarForce
  rw [actual_flux_sq (equal_area_pos hl) hy,actual_mag_factor hl,show -4*U r-2*x r i=(-4*U r)+(-2*x r i) by ring,exp_add]
  ring
theorem actual_scalar_binding {L r y dA dU ddx:ℝ}(hl:0<L)(hy:0<y){A U:ℝ→ℝ}{x xd:ℝ→LogX}
    (da:HasDerivAt A dA r)(du:HasDerivAt U dU r)(i:Fin 3)
    (dx:∀r,HasDerivAt (fun t=>x t i) (xd r i) r)
    (dxd:HasDerivAt (fun t=>xd t i) ddx r):
    originalScalarResidual L A U x r y i=
      ddx+2*(dA+dU)*xd r i-projectedForce L (U r) (x r) i:=by
  unfold originalScalarResidual projectedForce
  simp_rw [actual_scalar_force_binding hl hy,actual_radial_laplacian (equal_area_pos hl) hy da du dx dxd]
#print axioms actual_inner_binding
#print axioms actual_scalar_force_binding
#print axioms actual_scalar_binding
end AdS5CFT4.Gauge.TwistedMagnetic.IR
