import AdS5CFT4.Gauge.KKNonlinearTGaussianRadial
import AdS5CFT4.Gauge.KKNonlinearTGaussianCartesian
import AdS5CFT4.Gauge.KKNonlinearTFluxIntegral
/-! Actual six-dimensional Lebesgue measure disintegration
through the unit sphere and its radial measure r^5 dr.
This is Mathlib's genuine measure-preserving homeomorphism
away from the measure-zero origin, not an angular identity
assumed for the target matrix T. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli Real MeasureTheory Matrix Set
open scoped BigOperators
abbrev PosRadius:=Ioi (0:ℝ)
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs
    (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

theorem actual_radial_measure_integral(f:D3Transverse→ℝ)(ω:FiveSphere):
    (∫r:PosRadius,f (r.val•ω.val) ∂Measure.volumeIoiPow 5)=
      ∫r in Ioi (0:ℝ),r^5*f (r•ω.val):=by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtypeVal.pow_const 5).real_toNNReal)]
  rw [integral_subtype_comap measurableSet_Ioi (fun r:ℝ=>Real.toNNReal (r^5) • f (r•ω.val))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (Real.toNNReal (r^5)) • f (r•ω.val)=r^5*f (r•ω.val)
  rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),smul_eq_mul]

theorem actual_polar_integral(f:D3Transverse→ℝ)(hf:Integrable f):
    (∫x:D3Transverse,f x)=
      ∫ω:FiveSphere,(∫r in Ioi (0:ℝ),r^5*f (r•ω.val)) ∂sphereMeasure:=by
  let H:=homeomorphUnitSphereProd D3Transverse
  let μ:Measure D3Transverse:=volume
  have mp:MeasurePreserving H (μ.comap (↑)) (sphereMeasure.prod (Measure.volumeIoiPow 5)):=by
    simpa [H,μ,sphereMeasure,D3Transverse] using
      μ.measurePreserving_homeomorphUnitSphereProd
  have mps:MeasurePreserving H.symm (sphereMeasure.prod (Measure.volumeIoiPow 5)) (μ.comap (↑)):=
    MeasurePreserving.symm H.toMeasurableEquiv mp
  let f0:({(0:D3Transverse)}ᶜ:Set D3Transverse)→ℝ:=fun x=>f x.val
  have int0:Integrable f0 (μ.comap (↑)):=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  let g:FiveSphere×PosRadius→ℝ:=fun p=>f (p.2.val•p.1.val)
  have E:g=f0 ∘ H.symm:=by
    funext p
    simp [g,f0,H,Function.comp_def,homeomorphUnitSphereProd_symm_apply_coe]
  have ig:Integrable g (sphereMeasure.prod (Measure.volumeIoiPow 5)):=by
    rw [E]
    exact mps.integrable_comp_of_integrable int0
  calc
    _=∫x:({(0:D3Transverse)}ᶜ:Set D3Transverse),f0 x ∂(μ.comap (↑)):=by
      unfold f0
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _=∫p:FiveSphere×PosRadius,g p ∂sphereMeasure.prod (Measure.volumeIoiPow 5):=by
      rw [E]
      exact (mps.integral_comp (Homeomorph.measurableEmbedding _) f0).symm
    _=∫ω:FiveSphere,(∫r:PosRadius,f (r.val•ω.val) ∂Measure.volumeIoiPow 5) ∂sphereMeasure:=by
      simpa [g] using integral_prod g ig
    _=_:=by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (actual_radial_measure_integral f)

def euclideanGaussian(Ts:Mat)(x:D3Transverse):ℝ:=exp (-delta Ts (fun i=>x i))
theorem actual_warp_homogeneous(Ts:Mat)(x:Vec)(r:ℝ):
    delta Ts (r•x)=r^2*delta Ts x:=by
  unfold delta
  have E:action Ts (r•x)=r•action Ts x:=by
    unfold action
    exact Matrix.mulVec_smul _ _ _
  rw [E,dot_smul_left,dot_smul_right]
  ring

theorem actual_polar_warp_mass(Ts:Mat)(hp:positiveScalar Ts)(hi:Integrable (euclideanGaussian Ts)):
    (∫x:D3Transverse,euclideanGaussian Ts x)=
      ∫ω:FiveSphere,(delta Ts (fluxPoint ω))⁻¹^3 ∂sphereMeasure:=by
  rw [actual_polar_integral _ hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun ω=>?_ )
  have E:(fun r:ℝ=>r^5*euclideanGaussian Ts (r•ω.val))=
      fun r=>r^5*exp (-(delta Ts (fluxPoint ω))*r^2):=by
    funext r
    unfold euclideanGaussian
    change r^5*exp (-delta Ts (r•fluxPoint ω))=_
    rw [actual_warp_homogeneous]
    congr 2
    ring
  change (∫r in Ioi (0:ℝ),r^5*euclideanGaussian Ts (r•ω.val))=_
  rw [E,actual_radial_mass (delta_pos Ts hp _ (actual_fluxPoint_unit ω))]
#print axioms actual_polar_integral
#print axioms actual_polar_warp_mass
end AdS5CFT4.Gauge.KKNonAbelian
