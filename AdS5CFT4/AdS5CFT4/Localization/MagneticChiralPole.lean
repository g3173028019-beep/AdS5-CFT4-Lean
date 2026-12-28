import AdS5CFT4.Localization.MagneticChiralMeasured
import AdS5CFT4.Localization.ChiralArbitraryWilson
import AdS5CFT4.Localization.MagneticUnshifted
/-! Bind the general mixed displaced Slater integral to the literal
original massless magnetic measure with a single north-pole local
wave insertion. The real electric side is the independent S⁴ local
wave on the Weyl measure. The quotient cancellation works even at
zeros of the ground alternant, and both measured functions are L1. -/
open Matrix Finset MeasureTheory Real
open scoped BigOperators ComplexConjugate ENNReal
noncomputable section
namespace AdS5CFT4.Localization.MagneticChiral
open SelectedMagnetic ChiralSlater

def vacOcc(N:ℕ):Fin N→ℕ:=Fin.val
lemma vac_alt{N:ℕ}(B:cartan N)(z:ℂ)(x:cartan N):
    A (vacOcc N) B z x=MagneticAlternant.A B z x:=by
  rw [SelectedMagnetic.expansion,MagneticAlternant.expand_A]
  rfl
def poleWave{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):ℂ:=
  A ν B (imagShift z) x/A (vacOcc N) B (imagShift z) x
def magneticPoleDensity{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):ℂ:=
  (MagneticUnshifted.rho B z x:ℂ)*poleWave ν B z x
theorem actual_pole_density{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(x:cartan N):
    magneticPoleDensity ν B z x=rawDensity ν (vacOcc N) B z x:=by
  unfold magneticPoleDensity poleWave rawDensity opposite MagneticUnshifted.rho
  rw [vac_alt,vac_alt,MagneticMehta.reflected,Complex.ofReal_mul,Complex.real_smul,←Complex.mul_conj]
  unfold tilt MagneticUnshifted.h imagShift
  by_cases E:MagneticAlternant.A B ((z.im:ℂ)*Complex.I) x=0
  · simp [E]
  · field_simp [E]
theorem actual_pole_L1{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ):
    Integrable (magneticPoleDensity ν B z) (gaussianCartan N):=by
  apply (raw_integrable ν (vacOcc N) B z).congr
  filter_upwards with x
  exact (actual_pole_density ν B z x).symm
def magneticPole{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ):ℂ:=
  ∫x,magneticPoleDensity ν B z x ∂gaussianCartan N
theorem pole_measured{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ):
    magneticPole ν B z=raw ν (vacOcc N) B z:=by
  unfold magneticPole raw
  simp_rw [actual_pole_density]

lemma electric_source_L1{N:ℕ}(ν μ:Fin N→ℕ)(b:cartan N):
    Integrable (fun x↦exp (∑i,b i*x i)*(S (wave ν) x*S (wave μ) x)) (gaussianCartan N):=by
  let f:cartan N→ℂ:=fun x↦((S (wave ν) x*S (wave μ) x:ℝ):ℂ)
  have F:Integrable (fun x↦f (x+b)) (gaussianCartan N):=by
    apply (mixed_integrable ν μ b 1 1).congr
    filter_upwards with x
    unfold f
    change A ν b ((1:ℝ):ℂ) x*A μ b ((1:ℝ):ℂ) x=_
    rw [real_shift,real_shift,←Complex.ofReal_mul]
    simp
  have H:=tilt_integrable b f F
  apply H.re.congr
  filter_upwards with x
  change (Real.exp (∑i,b i*x i) • ((S (wave ν) x*S (wave μ) x:ℝ):ℂ)).re=_
  rw [Complex.real_smul,←Complex.ofReal_mul,Complex.ofReal_re]
def electricPoleDensity{N:ℕ}(ν:Fin N→ℕ)(b:cartan N)(x:cartan N):ℝ:=
  exp (∑i,b i*x i)*ChiralArbitrary.localWave ν x
def electricPole{N:ℕ}(ν:Fin N→ℕ)(b:cartan N):ℝ:=
  ∫x,electricPoleDensity ν b x ∂weylMeasure N
lemma electric_density{N:ℕ}(ν:Fin N→ℕ)(b:cartan N)(x:cartan N):
    weylWeight x*electricPoleDensity ν b x=
      exp (∑i,b i*x i)*(S (wave ν) x*S (wave (vacOcc N)) x):=by
  unfold electricPoleDensity
  rw [mul_left_comm,ChiralArbitrary.density]
  rfl
theorem electric_pole_L1{N:ℕ}(ν:Fin N→ℕ)(b:cartan N):
    Integrable (electricPoleDensity ν b) (weylMeasure N):=by
  have M:Measurable (weylWeight (N:=N)):=by
    simp_rw [show (weylWeight:cartan N→ℝ)=fun x↦(∏i:Fin N,∏j∈Ioi i,(x j-x i))^2 from funext weylWeight_differences]
    fun_prop
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul' (f:=fun x:cartan N↦ENNReal.ofReal (weylWeight x)) (ENNReal.measurable_ofReal.comp M)
    (ae_of_all _ (fun _↦ENNReal.ofReal_lt_top))]
  apply (electric_source_L1 ν (vacOcc N) b).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (show 0≤weylWeight x from sq_nonneg _),smul_eq_mul,electric_density]
theorem electric_pole_measured{N:ℕ}(ν:Fin N→ℕ)(b:cartan N):
    electricPole ν b=electricMixed ν (vacOcc N) b:=by
  unfold electricPole electricMixed
  rw [integral_weylMeasure]
  simp_rw [electric_density]
theorem physical_pole_phase{N:ℕ}(ν:Fin N→ℕ)(B:cartan N)(z:ℂ)(Z:z≠0)(J:ℕ)
    (G:(∑i,ν i)=(∑i:Fin N,i.val)+J):
    magneticPole ν B z=(z/(‖z‖:ℂ))^J*(electricPole ν (fun i↦‖z‖*B i):ℂ):=by
  rw [pole_measured,electric_pole_measured]
  exact phase_dictionary ν (vacOcc N) B z Z J G
#print axioms actual_pole_density
#print axioms actual_pole_L1
#print axioms electric_pole_L1
#print axioms physical_pole_phase
end AdS5CFT4.Localization.MagneticChiral
