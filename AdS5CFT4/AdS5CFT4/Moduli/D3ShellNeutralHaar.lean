import AdS5CFT4.Moduli.D3ShellNeutralAngular
import AdS5CFT4.Moduli.D3ShellWMass
import AdS5CFT4.Moduli.CoulombThresholdSinglet
/-! The normalized measured sphere distribution of the selected
gauge-invariant neutral massive-pair spectral contribution.
The mass coordinate uses the original Coulomb W mass; the five
physical scalar polarizations are counted independently. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Set Filter MeasureTheory Metric
open AdS5CFT4.Moduli.Multi.Shell AdS5CFT4.Moduli.Multi.Shell.Mass CoulombThreshold
open scoped ENNReal Interval Topology InnerProductSpace

local instance : IsFiniteMeasure sphereMeasure :=
 inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

def axialDensity(v a x:ℝ):ℝ:=sqrt (1-2*v^2*(1-x)/a^2)/(16*π^2)

theorem axial_density_sq {a:ℝ}(ap:0<a)(v m x:ℝ)(h:m^2=2*v^2*(1-x)):
 threshold m (4*a^2)=axialDensity v a x:=by
 rw [threshold_sqrt ap,div_pow,h]
 rfl

theorem actual_axial_density {a:ℝ}(ap:0<a)(v:ℝ)(u ω:FiveSphere):
 threshold (wMass v u ω) (4*a^2)=axialDensity v a (inner ℝ u.val ω.val):=
 axial_density_sq ap _ _ _ (actual_wMass_sq v u ω)

theorem actual_angular_density {a:ℝ}(ap:0<a)(v θ:ℝ):
 threshold (massCoord v θ) (4*a^2)=axialDensity v a (cos θ):=
 axial_density_sq ap _ _ _ (cutoff_square v θ)

theorem actual_angular_moment {v a:ℝ}(ap:0<a):
 angularMoment (fun x=>ENNReal.ofReal (axialDensity v a x))=
  ENNReal.ofReal (∫θ in (0:ℝ)..π,sin θ^4*threshold (massCoord v θ) (4*a^2)):=by
 unfold angularMoment
 have E(θ:ℝ):ENNReal.ofReal (sin θ^4)*ENNReal.ofReal (axialDensity v a (cos θ))=
   ENNReal.ofReal (sin θ^4*threshold (massCoord v θ) (4*a^2)):=by
  rw [←ENNReal.ofReal_mul (by positivity : 0≤sin θ^4),actual_angular_density ap]
 simp_rw [E]
 have C:Continuous (fun θ=>sin θ^4*threshold (massCoord v θ) (4*a^2)):=by
  simp_rw [actual_angular_density ap]
  unfold axialDensity
  fun_prop
 have I:IntegrableOn _ (Ioo (0:ℝ) π):=
  (C.integrableOn_Icc).mono_set Ioo_subset_Icc_self
 rw [←ofReal_integral_eq_lintegral_ofReal I
   (ae_of_all _ (fun θ=>by change 0≤sin θ^4*threshold (massCoord v θ) (4*a^2);rw [actual_angular_density ap];unfold axialDensity;positivity)),
   ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le Real.pi_pos.le]

def measuredSpectrum(v a:ℝ)(u:FiveSphere):ℝ:=
 (∫ω:FiveSphere,threshold (wMass v u ω) (4*a^2) ∂sphereMeasure)/π^3

theorem actual_Haar_spectrum {a:ℝ}(ap:0<a)(v:ℝ)(u:FiveSphere):
 measuredSpectrum v a u=angularSpectrum v a:=by
 have M:Measurable (axialDensity v a):=by unfold axialDensity;fun_prop
 have H:=actual_sphere_angular_measure u.val (mem_sphere_zero_iff_norm.mp u.property)
   (fun x=>ENNReal.ofReal (axialDensity v a x)) M.ennreal_ofReal
 rw [actual_angular_moment ap] at H
 simp_rw [←actual_axial_density ap] at H
 have meas:Measurable (fun ω:FiveSphere=>threshold (wMass v u ω) (4*a^2)):=by
  simp_rw [actual_axial_density ap]
  exact M.comp (by fun_prop)
 have nonneg:0≤ᵐ[sphereMeasure] fun ω=>threshold (wMass v u ω) (4*a^2):=
  ae_of_all _ (fun ω=>by change 0≤threshold (wMass v u ω) (4*a^2);rw [actual_axial_density ap];unfold axialDensity;positivity)
 have J:(∫ω:FiveSphere,threshold (wMass v u ω) (4*a^2) ∂sphereMeasure)=
    area5.toReal*(∫θ in (0:ℝ)..π,sin θ^4*threshold (massCoord v θ) (4*a^2)):=by
  rw [integral_eq_lintegral_of_nonneg_ae nonneg meas.aestronglyMeasurable,H,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg Real.pi_pos.le
      (fun θ _=>by rw [actual_angular_density ap];unfold axialDensity;positivity))]
 unfold measuredSpectrum angularSpectrum
 rw [J]
 have A:=total_area_relation u
 have E:area5.toReal/(π^3)=8/(3*π):=by
  field_simp [pi_ne_zero]
  have G:(3*area5.toReal-8*π^2)*π=0:=by linear_combination -8*A
  have Z:3*area5.toReal-8*π^2=0:=(mul_eq_zero.mp G).resolve_right pi_ne_zero
  linarith
 rw [←E]
 ring

def physicalSingletSpectrum(v a:ℝ)(u:FiveSphere):ℝ:=5*measuredSpectrum v a u

theorem true_low_singlet {v:ℝ}(vp:0<v)(u:FiveSphere):
 Tendsto (fun a=>physicalSingletSpectrum v a u/(2*a)^5) (𝓝[>]0)
   (𝓝 (5/(6144*π^2*v^5))) :=by
 have J: Tendsto (fun a=>5*(angularSpectrum v a/(2*a)^5)) (𝓝[>]0)
   (𝓝 (5*(1/(6144*π^2*v^5)))):=(low_angular_spectrum vp).const_mul 5
 rw [show 5*(1/(6144*π^2*v^5))=5/(6144*π^2*v^5) by ring] at J
 apply J.congr'
 filter_upwards [self_mem_nhdsWithin] with a ha
 rw [physicalSingletSpectrum,actual_Haar_spectrum ha]
 ring

#print axioms actual_Haar_spectrum
#print axioms true_low_singlet
end AdS5CFT4.Moduli.ShellNeutral
