import AdS5CFT4.Gauge.KKNonlinearTGaussianPolar
import AdS5CFT4.Gauge.KKNonlinearTGram
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! Actual arbitrary positive matrix warp angular integral.
Calculate the same true Euclidean Gaussian by Cartesian
change of variables with an actual Gram factor and by true
sphere-radius disintegration. Result is independent of all
scalar moduli on det T=1, without assuming diagonal T. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Real MeasureTheory Matrix Set
open scoped BigOperators
set_option maxRecDepth 1800

theorem actual_euclideanGauss(Ts A:Mat)(hA:A.det≠0)(hT:Ts=Aᵀ*A):
    (∫x:D3Transverse,euclideanGaussian Ts x)=π^3/sqrt Ts.det:=by
  have J: (∫x:D3Transverse,euclideanGaussian Ts x)=∫x:Vec,exp (-delta Ts x):=by
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp I).integral_comp
      (MeasurableEquiv.measurableEmbedding _) (fun x:Vec=>exp (-delta Ts x))
  rw [J,hT,actual_det_factor]
  exact actual_sixGauss A hA

theorem actual_angular_mass_factor(Ts A:Mat)(hA:A.det≠0)(hT:Ts=Aᵀ*A)(hp:positiveScalar Ts):
    (∫ω:FiveSphere,(delta Ts (fluxPoint ω))⁻¹^3 ∂sphereMeasure)=π^3/sqrt Ts.det:=by
  have J:=actual_euclideanGauss Ts A hA hT
  have C:(∫x:D3Transverse,euclideanGaussian Ts x)=π^3/|A.det|:=by
    rw [J,congrArg Matrix.det hT,actual_det_factor]
  have hI:Integrable (euclideanGaussian Ts):=by
    by_contra hn
    rw [integral_undef hn] at C
    exact (div_ne_zero (pow_ne_zero _ pi_ne_zero) (abs_ne_zero.mpr hA)) C.symm
  rw [←actual_polar_warp_mass Ts hp hI,J]

theorem actual_non_diagonal_angular_mass(Ts:Mat)(hs:Tsᵀ=Ts)(hp:positiveScalar Ts):
    (∫ω:FiveSphere,(delta Ts (fluxPoint ω))⁻¹^3 ∂sphereMeasure)=π^3/sqrt Ts.det:=by
  obtain ⟨A,hA,hT⟩:=real_positive_Gram Ts hs hp
  exact actual_angular_mass_factor Ts A hA hT hp
theorem actual_unimodular_angular_mass(Ts:Mat)(hs:Tsᵀ=Ts)(hp:positiveScalar Ts)(hT:Ts.det=1):
    (∫ω:FiveSphere,(delta Ts (fluxPoint ω))⁻¹^3 ∂sphereMeasure)=π^3:=by
  rw [actual_non_diagonal_angular_mass Ts hs hp,hT,sqrt_one,div_one]
#print axioms actual_euclideanGauss
#print axioms actual_non_diagonal_angular_mass
#print axioms actual_unimodular_angular_mass
end AdS5CFT4.Gauge.KKNonAbelian
