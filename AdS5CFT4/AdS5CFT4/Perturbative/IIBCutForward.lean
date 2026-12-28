import AdS5CFT4.Perturbative.IIBCutTreeKinematics

/-! The actual forward scalar discontinuity from the two tree factors
and polarization-sum s⁴ is a finite integral despite simultaneous
massless collinear poles. The first R⁴/contact-tree interference is
an independent single-pole integral. The convention here strips all
overall unitarity factors, including π/[2(2π)^10] if using the
rescaled physical momentum convention of D'Hoker–Green C.3.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Metric Real Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped ENNReal RealInnerProductSpace

def forwardDensity (Q:ℝ)(u:Sphere8)(p:P10):ℝ≥0∞:=
  ENNReal.ofReal ((mandS Q)^4*(tree Q u p)^2)
def interferenceDensity (Q κ:ℝ)(u:Sphere8)(p:P10):ℝ≥0∞:=
  ENNReal.ofReal ((mandS Q)^4*2*κ*tree Q u p)

theorem forwardDensity_meas (Q:ℝ)(u:Sphere8):Measurable (forwardDensity Q u):=by
  unfold forwardDensity
  exact (measurable_const.mul ((tree_meas Q u).pow_const 2)).ennreal_ofReal
theorem interference_meas (Q κ:ℝ)(u:Sphere8):Measurable (interferenceDensity Q κ u):=by
  unfold interferenceDensity
  exact (measurable_const.mul (tree_meas Q u)).ennreal_ofReal

theorem forward_on_shell {Q:ℝ}(hq:0<Q)(u ω:Sphere8):
    forwardDensity Q u (momentum Q ω)=ENNReal.ofReal (16/Q^4)*polePower 2 (inner ℝ u.val ω.val):=by
  rw [forwardDensity,mandS_exact,tree_on_shell hq,polePower,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hq.ne']
  ring

theorem interference_on_shell {Q κ:ℝ}(hq:0<Q)(hk:0≤κ)(u ω:Sphere8):
    interferenceDensity Q κ u (momentum Q ω)=ENNReal.ofReal (8*κ*Q^2)*polePower 1 (inner ℝ u.val ω.val):=by
  rw [interferenceDensity,mandS_exact,tree_on_shell hq,polePower,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hq.ne']
  ring

def forwardCut (Q:ℝ)(u:Sphere8):ℝ≥0∞:=∫⁻p,forwardDensity Q u p ∂phaseMeasure Q
def interferenceCut (Q κ:ℝ)(u:Sphere8):ℝ≥0∞:=∫⁻p,interferenceDensity Q κ u p ∂phaseMeasure Q

theorem forward_cut_exact {Q:ℝ}(hq:0<Q)(u:Sphere8):
    forwardCut Q u=ENNReal.ofReal (π^4*Q^2/72):=by
  rw [forwardCut,phase_read Q (forwardDensity_meas Q u),density_center hq]
  simp_rw [forward_on_shell hq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      double_pole_exact (mem_sphere_zero_iff_norm.mp u.property),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hq.ne']
  ring

theorem interference_cut_exact {Q κ:ℝ}(hq:0<Q)(hk:0≤κ)(u:Sphere8):
    interferenceCut Q κ u=ENNReal.ofReal (π^4*κ*Q^8/180):=by
  rw [interferenceCut,phase_read Q (interference_meas Q κ u),density_center hq]
  simp_rw [interference_on_shell hq hk]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    single_pole_exact (mem_sphere_zero_iff_norm.mp u.property),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem forward_cut_finite {Q:ℝ}(hq:0<Q)(u:Sphere8):forwardCut Q u≠⊤:=by
  rw [forward_cut_exact hq];exact ENNReal.ofReal_ne_top

theorem forward_cut_positive {Q:ℝ}(hq:0<Q)(u:Sphere8):0<forwardCut Q u:=by
  rw [forward_cut_exact hq,ENNReal.ofReal_pos];positivity

/-- For the tree's first higher derivative R⁴ coefficient κ=2ζ(3),
the raw interference term is π⁴ζ(3)s⁴/90, s=Q². -/
theorem first_string_interference {Q z:ℝ}(hq:0<Q)(hz:0≤z)(u:Sphere8):
    interferenceCut Q (2*z) u=ENNReal.ofReal (π^4*z*(Q^2)^4/90):=by
  rw [interference_cut_exact hq (by positivity)]
  congr 1
  ring

#print axioms forward_cut_exact
#print axioms interference_cut_exact
#print axioms first_string_interference
end AdS5CFT4.Perturbative.IIBCut
