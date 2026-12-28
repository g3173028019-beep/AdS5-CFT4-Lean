import AdS5CFT4.Gauge.BjorkenProjection
import AdS5CFT4.Gauge.BjorkenConservation
/-! Neutral conformal BRSSS constitutive law on the actual Bjorken
geometry. This is a second-gradient effective input (not full QFT).
The previously derived actual vorticity and curvature vanish, and
the actual STF projections yield independent longitudinal/transverse
pressures and the nonlinear energy equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set Filter
open scoped Topology
def longitudinal (E η tr lam:ℝ→ℝ) (τ:ℝ):ℝ:=
  E τ/3-4*η τ/(3*τ)+8*(lam τ-η τ*tr τ)/(9*τ^2)
def transverse (E η tr lam:ℝ→ℝ) (τ:ℝ):ℝ:=
  E τ/3+2*η τ/(3*τ)-4*(lam τ-η τ*tr τ)/(9*τ^2)
def brsssStress (E η tr lam:ℝ→ℝ) (X:Point) (i j:Axis):ℝ:=
  (4*E (X 0)/3)*velocity X i*velocity X j+E (X 0)/3*inverse X i j-
  η (X 0)*shear X i j+
  η (X 0)*tr (X 0)*(stf X (convectiveShear X) i j+expansion X/3*shear X i j)+
  lam (X 0)*stf X (shearSquare X) i j
theorem brsss_actual (E η tr lam:ℝ→ℝ) (X:Point) (h:0<X 0) (i j:Axis):
    brsssStress E η tr lam X i j=stress E (longitudinal E η tr lam) (transverse E η tr lam) X i j:=by
  unfold brsssStress
  rw [convective_stf X h,square_stf X h]
  change (4*E (X 0)/3)*velocity X i*velocity X j+E (X 0)/3*inverse X i j-
    η (X 0)*shear X i j+η (X 0)*tr (X 0)*relaxationTensor X i j+lam (X 0)*quadraticTensor X i j=_
  rw [shear_actual X h,relaxation_actual X h,quadratic_actual X h]
  fin_cases i <;>fin_cases j <;>norm_num [velocity,inverse,shearDiag,relaxationDiag,quadraticDiag,stress,longitudinal,transverse] <;>field_simp [h.ne'] <;>ring
theorem conformal_pressure_trace (E η tr lam:ℝ→ℝ) (τ:ℝ):
    -E τ+longitudinal E η tr lam τ+2*transverse E η tr lam τ=0:=by unfold longitudinal transverse;ring
def covDivergence (T:Point→Axis→Axis→ℝ) (X:Point) (ν:Axis):ℝ:=
  ∑μ:Axis,(coordPart (fun Y=>T Y μ ν) X μ+
    ∑ρ:Axis, (conn X μ μ ρ*T X ρ ν+conn X ν μ ρ*T X μ ρ))
theorem actual_brsss_div (E η tr lam:ℝ→ℝ) (X:Point) (h:0<X 0) (ν:Axis):
    covDivergence (brsssStress E η tr lam) X ν=divStress E (longitudinal E η tr lam) (transverse E η tr lam) X ν:=by
  unfold covDivergence divStress
  apply Finset.sum_congr rfl
  intro μ hm
  have P:(fun u=>brsssStress E η tr lam (shift X μ u) μ ν)=ᶠ[𝓝 0]
      (fun u=>stress E (longitudinal E η tr lam) (transverse E η tr lam) (shift X μ u) μ ν):=by
    filter_upwards [shift_time_pos X h μ] with u hu
    exact brsss_actual E η tr lam (shift X μ u) hu μ ν
  have A:coordPart (fun Y=>brsssStress E η tr lam Y μ ν) X μ=
      coordPart (fun Y=>stress E (longitudinal E η tr lam) (transverse E η tr lam) Y μ ν) X μ:=P.deriv_eq
  rw [A];simp_rw [brsss_actual E η tr lam X h]
theorem bjorken_energy_equation {E η tr lam:ℝ→ℝ} {X:Point} (h:0<X 0) {d:ℝ} (D:HasDerivAt E d (X 0)):
    (∀ν:Axis,covDivergence (brsssStress E η tr lam) X ν=0) ↔
      d= -4*E (X 0)/(3*X 0)+4*η (X 0)/(3*(X 0)^2)+8*(η (X 0)*tr (X 0)-lam (X 0))/(9*(X 0)^3):=by
  simp_rw [actual_brsss_div E η tr lam X h]
  rw [conservation_iff h D]
  unfold longitudinal
  have H: -(E (X 0)+(E (X 0)/3-4*η (X 0)/(3*X 0)+8*(lam (X 0)-η (X 0)*tr (X 0))/(9*(X 0)^2)))/(X 0)=
    -4*E (X 0)/(3*X 0)+4*η (X 0)/(3*(X 0)^2)+8*(η (X 0)*tr (X 0)-lam (X 0))/(9*(X 0)^3):=by field_simp [h.ne'];ring
  rw [H]
#print axioms brsss_actual
#print axioms bjorken_energy_equation
end AdS5CFT4.Gauge.Bjorken
