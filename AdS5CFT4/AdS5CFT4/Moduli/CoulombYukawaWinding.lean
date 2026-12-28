import AdS5CFT4.Moduli.CoulombYukawaFrameCover
import AdS5CFT4.Moduli.CoulombYukawaFiveForm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-! The normalized five-form period of the actual chiral mass
map, with the real scalar orientation (Re₁, Im₁, Re₂, Im₂, Re₃, Im₃).
The usual odd Chern/winding coefficient is the specified
topological normalization, not a derivation of the full
quantum W multiplet determinant. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar Matrix MeasureTheory Metric Set
open scoped Matrix InnerProductSpace

abbrev MassSphere:=Metric.sphere (0:E6) 1
def massSphereMeasure:Measure MassSphere:=(volume:Measure E6).toSphere

theorem real_mass_dimension:Module.finrank ℝ E6=6:=by
  calc
    _=Module.finrank ℝ ℂ*Module.finrank ℂ E6:=(Module.finrank_mul_finrank ℝ ℂ E6).symm
    _=6:=by simp [E6,Complex.finrank_real_complex]

theorem mass_sphere_area:massSphereMeasure.real univ=Real.pi^3:=by
  rw [massSphereMeasure,Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (show Module.finrank ℝ E6=2*3 by rw [real_mass_dimension]) _ _]
  norm_num [real_mass_dimension,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤Real.pi^3/6)]
  <;>ring

theorem sphere_unit(ω:MassSphere):‖(ω:E6)‖=1:=by
  simpa [Metric.mem_sphere,dist_zero_right] using ω.property

def properFrame(ω:MassSphere):E6≃ₗᵢ[ℝ]E6:=
  Classical.choose (every_unit_proper_frame (ω:E6) (sphere_unit ω))

theorem properFrame_spec(ω:MassSphere):
    orientationDet (properFrame ω)=1 ∧ transformedNormal (properFrame ω)=(ω:E6):=
  Classical.choose_spec (every_unit_proper_frame (ω:E6) (sphere_unit ω))

def formDensity(ω:MassSphere):ℂ:=
  tracedFiveForm (ω:E6) (transformedTangent (properFrame ω))

theorem actual_form_density(ω:MassSphere):formDensity ω= -(Nat.factorial 5:ℂ)*4*Complex.I:=by
  unfold formDensity
  rw [←(properFrame_spec ω).2]
  exact actual_five_form_frame (properFrame ω) (properFrame_spec ω).1

def massMapPeriod:ℂ:=∫ω:MassSphere,formDensity ω ∂massSphereMeasure

theorem actual_five_form_period:massMapPeriod= -(480:ℂ)*Complex.I*(Real.pi^3:ℝ):=by
  unfold massMapPeriod
  simp_rw [actual_form_density,integral_const,mass_sphere_area]
  norm_num [Nat.factorial,Complex.real_smul]
  ring

def oddWinding:ℂ:=2/((2*(Real.pi:ℂ)*Complex.I)^3*(Nat.factorial 5:ℂ))*massMapPeriod

theorem actual_unit_winding:oddWinding=1:=by
  unfold oddWinding
  rw [actual_five_form_period]
  norm_num [Nat.factorial,pow_succ,Complex.I_mul_I,Complex.ofReal_pow] <;>
    field_simp [Complex.I_ne_zero,show (Real.pi:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring_nf <;>norm_num [Complex.I_sq]

#print axioms real_mass_dimension
#print axioms mass_sphere_area
#print axioms actual_five_form_period
#print axioms actual_unit_winding
end AdS5CFT4.Moduli.YukawaWinding
