import AdS5CFT4.Localization.MagneticChiralChargeTwo
/-! The actual centered charge-two polynomial at the shifted
north pole. Both complex and real charge-two density identities
follow from the two occupied Slater waves, with Weyl zero factors
handled before performing any integration. -/
open Real MeasureTheory Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open SelectedMagnetic ChiralSlater

def quadraticMagDensity(B:cartan 2)(z:ℂ)(x:cartan 2):ℂ:=
  (MagneticUnshifted.rho B z x:ℂ)*(cg B (imagShift z) x^2/2-3)
theorem magnetic_quadratic_density(B:cartan 2)(z:ℂ)(x:cartan 2):
    quadraticMagDensity B z x=
      (1/2:ℂ)*magneticPoleDensity rowOcc B z x-(3/2:ℂ)*magneticPoleDensity columnOcc B z x:=by
  by_cases E:A (vacOcc 2) B (imagShift z) x=0
  · have F:=E
    rw [vac_alt] at F
    simp [quadraticMagDensity,MagneticUnshifted.rho,magneticPoleDensity,poleWave,E,imagShift] at F ⊢
    simp [F]
  · unfold quadraticMagDensity magneticPoleDensity poleWave
    have F:(1/2:ℂ)*(A rowOcc B (imagShift z) x/A (vacOcc 2) B (imagShift z) x)-
        (3/2:ℂ)*(A columnOcc B (imagShift z) x/A (vacOcc 2) B (imagShift z) x)=
          cg B (imagShift z) x^2/2-3:=by
      calc
        _=((1/2:ℂ)*A rowOcc B (imagShift z) x-
            (3/2:ℂ)*A columnOcc B (imagShift z) x)/A (vacOcc 2) B (imagShift z) x:=by
              simp only [div_eq_mul_inv];ring
        _=_:=by rw [charge2_polynomial,mul_div_cancel_right₀ _ E]
    rw [←F]
    ring
theorem magnetic_quadratic_L1(B:cartan 2)(z:ℂ):
    Integrable (quadraticMagDensity B z) (gaussianCartan 2):=by
  have I:Integrable (fun x:cartan 2↦(1/2:ℂ)*magneticPoleDensity rowOcc B z x) (gaussianCartan 2):=
    (actual_pole_L1 rowOcc B z).const_mul _
  have J:Integrable (fun x:cartan 2↦(3/2:ℂ)*magneticPoleDensity columnOcc B z x) (gaussianCartan 2):=
    (actual_pole_L1 columnOcc B z).const_mul _
  apply (I.sub J).congr
  filter_upwards with x
  exact (magnetic_quadratic_density B z x).symm

def quadraticMag(B:cartan 2)(z:ℂ):ℂ:=∫x,quadraticMagDensity B z x ∂gaussianCartan 2
theorem magnetic_quadratic_linear(B:cartan 2)(z:ℂ):
    quadraticMag B z=(1/2:ℂ)*magneticPole rowOcc B z-(3/2:ℂ)*magneticPole columnOcc B z:=by
  unfold quadraticMag magneticPole
  simp_rw [magnetic_quadratic_density]
  rw [integral_sub ((actual_pole_L1 rowOcc B z).const_mul (1/2:ℂ))
      ((actual_pole_L1 columnOcc B z).const_mul (3/2:ℂ)),
    integral_const_mul,integral_const_mul]
lemma electric_quadratic_density(b:cartan 2)(x:cartan 2):
    weylWeight x*(exp (∑i,b i*x i)*(ChiralQuadratic.Q x-3))=
      (1/2:ℝ)*(exp (∑i,b i*x i)*(S (wave rowOcc) x*S (ground 2) x))-
      (3/2:ℝ)*(exp (∑i,b i*x i)*(S (wave columnOcc) x*S (ground 2) x)):=by
  have E:weylWeight x=(S (ground 2) x)^2:=by unfold weylWeight;rw [vacuum]
  rw [E]
  calc
    _=exp (∑i,b i*x i)*((ChiralQuadratic.Q x-3)*S (ground 2) x)*S (ground 2) x:=by ring
    _=_:=by rw [←real_combo];ring
def quadraticElectric(b:cartan 2):ℝ:=
  ∫x,exp (∑i,b i*x i)*(ChiralQuadratic.Q x-3) ∂weylMeasure 2
theorem electric_quadratic_linear(b:cartan 2):
    quadraticElectric b=(1/2:ℝ)*electricPole rowOcc b-(3/2:ℝ)*electricPole columnOcc b:=by
  unfold quadraticElectric
  rw [integral_weylMeasure,electric_pole_measured,electric_pole_measured]
  simp_rw [electric_quadratic_density]
  unfold electricMixed
  have I:Integrable (fun x:cartan 2↦(1/2:ℝ)*(exp (∑i,b i*x i)*(S (wave rowOcc) x*S (ground 2) x))) (gaussianCartan 2):=
    (electric_source_L1 rowOcc (vacOcc 2) b).const_mul _
  have J:Integrable (fun x:cartan 2↦(3/2:ℝ)*(exp (∑i,b i*x i)*(S (wave columnOcc) x*S (ground 2) x))) (gaussianCartan 2):=
    (electric_source_L1 columnOcc (vacOcc 2) b).const_mul _
  rw [integral_sub I J,integral_const_mul,integral_const_mul]
  rfl
theorem quadratic_phase(B:cartan 2)(z:ℂ)(Z:z≠0):
    quadraticMag B z=(z/(‖z‖:ℂ))^2*(quadraticElectric (fun i↦‖z‖*B i):ℂ):=by
  rw [magnetic_quadratic_linear,physical_pole_phase rowOcc B z Z 2 row_grade,
    physical_pole_phase columnOcc B z Z 2 column_grade,electric_quadratic_linear]
  push_cast
  ring
#print axioms magnetic_quadratic_L1
#print axioms electric_quadratic_linear
#print axioms quadratic_phase
end AdS5CFT4.Localization.MagneticChiral
