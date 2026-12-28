import AdS5CFT4.Moduli.D3ShellNeutralHaar
/-! The actual product Haar ensemble of two independently sampled
centres gives the same invariant neutral spectrum as the conditional
probe-centre measurement. This is a classical sampling benchmark,
not an interacting wavefunction or an order-of-limits assertion. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Set Filter MeasureTheory Metric
open AdS5CFT4.Moduli.Multi.Shell AdS5CFT4.Moduli.Multi.Shell.Mass CoulombThreshold
open scoped ENNReal Interval Topology InnerProductSpace

local instance : IsFiniteMeasure sphereMeasure :=
 inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def pairDensity(v a:ℝ)(z:FiveSphere×FiveSphere):ℝ:=threshold (wMass v z.1 z.2) (4*a^2)
def measuredPairSinglet(v a:ℝ):ℝ:=
 5*(∫z,pairDensity v a z ∂sphereMeasure.prod sphereMeasure)/(π^3)^2

theorem pair_density_bound {a:ℝ}(ap:0<a)(v:ℝ)(z:FiveSphere×FiveSphere):
 ‖pairDensity v a z‖≤1/(16*π^2):=by
 rw [pairDensity,threshold_sqrt ap,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw [sqrt_le_one]
 nlinarith

theorem actual_pair_spectrum {a:ℝ}(ap:0<a)(v:ℝ):
 measuredPairSinglet v a=5*angularSpectrum v a:=by
 have M:Measurable (pairDensity v a):=by
  unfold pairDensity
  simp_rw [actual_axial_density ap]
  unfold axialDensity
  fun_prop
 have I:Integrable (pairDensity v a) (sphereMeasure.prod sphereMeasure):=
  Integrable.of_bound M.aestronglyMeasurable _ (ae_of_all _ (pair_density_bound ap v))
 have J(u:FiveSphere):(∫ω:FiveSphere,pairDensity v a (u,ω) ∂sphereMeasure)=π^3*angularSpectrum v a:=by
  have E:=actual_Haar_spectrum ap v u
  unfold measuredSpectrum at E
  have Q:=(div_eq_iff (pow_ne_zero 3 pi_ne_zero)).mp E
  simpa [pairDensity,mul_comm] using Q
 unfold measuredPairSinglet
 rw [integral_prod _ I]
 simp_rw [J]
 rw [integral_const,smul_eq_mul,fiveSphere_area]
 field_simp [pi_ne_zero]

theorem actual_low_pair_singlet {v:ℝ}(vp:0<v):
 Tendsto (fun a=>measuredPairSinglet v a/(2*a)^5) (𝓝[>]0)
    (𝓝 (5/(6144*π^2*v^5))) :=by
 have J: Tendsto (fun a=>5*(angularSpectrum v a/(2*a)^5)) (𝓝[>]0)
   (𝓝 (5*(1/(6144*π^2*v^5)))):=(low_angular_spectrum vp).const_mul 5
 rw [show 5*(1/(6144*π^2*v^5))=5/(6144*π^2*v^5) by ring] at J
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin] with a ha
 rw [actual_pair_spectrum ha]
 ring

#print axioms actual_pair_spectrum
#print axioms actual_low_pair_singlet
end AdS5CFT4.Moduli.ShellNeutral
