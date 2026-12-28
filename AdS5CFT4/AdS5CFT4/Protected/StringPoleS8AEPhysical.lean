import AdS5CFT4.Protected.StringPoleFullPhysical
import AdS5CFT4.Protected.StringPoleS8Moments

/-! Integer crossed invariants are null angular sets for the
actual S8 measure. Thus the real polynomial residue represents the
genuine meromorphic pole coefficient almost everywhere on the
original physical angular sphere, without evaluating the Gamma
amplitude exactly at overlapping poles. -/
noncomputable section
namespace AdS5CFT4.Protected.StringPole
open MeasureTheory Real Set Filter
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open AdS5CFT4.Perturbative.IIBCut
open scoped ENNReal Topology RealInnerProductSpace

lemma interval_cos_noatom(c:ℝ):
 (volume.restrict (Ioo (0:ℝ) π)) {θ:ℝ|cos θ=c}=0:=by
 rw [Measure.restrict_apply ((isClosed_eq continuous_cos continuous_const).measurableSet)]
 have H:({θ:ℝ|cos θ=c}∩Ioo 0 π).Subsingleton:=by
  intro x hx y hy
  apply strictAntiOn_cos.injOn (Ioo_subset_Icc_self hx.2) (Ioo_subset_Icc_self hy.2)
  exact hx.1.trans hy.1.symm
 exact H.measure_zero volume

theorem angle_noatom(u:Ambient9)(hu:‖u‖=1)(c:ℝ):
 sphere8Measure {ω:Sphere8|cosCoord u ω=c}=0:=by
 let f:ℝ→ℝ≥0∞:=({c}:Set ℝ).indicator (fun _=>1)
 have fm:Measurable f:=measurable_const.indicator (measurableSet_singleton c)
 have H:=actual_sphere_angular_measure u hu f fm
 have B:angularMoment f=0:=by
  unfold angularMoment
  rw [←lintegral_zero]
  have Z:∀ᵐ θ:ℝ ∂(volume.restrict (Ioo (0:ℝ) π)),cos θ≠c:=by
   apply ae_iff.mpr
   simpa only [not_ne_iff] using interval_cos_noatom c
  apply lintegral_congr_ae
  filter_upwards [Z] with θ hθ
  simp [f,hθ]
 rw [B,mul_zero] at H
 have M:MeasurableSet {ω:Sphere8|cosCoord u ω=c}:=
   (isClosed_eq (coordinate_continuous u) continuous_const).measurableSet
 have E:(fun ω:Sphere8=>f (inner ℝ u ω.val))=
   ({ω:Sphere8|cosCoord u ω=c}:Set Sphere8).indicator (fun _=>1):=by
  funext ω
  by_cases Q:cosCoord u ω=c <;>simp [f,cosCoord] at Q ⊢ <;>simp [Q]
 rw [E,lintegral_indicator M,lintegral_const,one_mul,Measure.restrict_apply_univ] at H
 exact H

theorem generic_angle(u:Ambient9)(hu:‖u‖=1)(n:ℕ):
 ∀ᵐ ω:Sphere8 ∂sphere8Measure,NonIntegral (crossed n (cosCoord u ω)):=by
 unfold NonIntegral
 apply ae_all_iff.mpr
 intro z
 have H:∀ᵐ ω:Sphere8 ∂sphere8Measure,cosCoord u ω≠1-2*(z:ℝ)/(n+1):=by
  apply ae_iff.mpr
  simpa only [not_ne_iff] using angle_noatom u hu (1-2*(z:ℝ)/(n+1))
 filter_upwards [H] with ω h
 intro E
 apply h
 unfold crossed at E
 have P:0<(n:ℝ)+1:=by positivity
 field_simp [P.ne']
 linear_combination -2*E

theorem actual_residue_ae(u:Ambient9)(hu:‖u‖=1)(n:ℕ):
 ∀ᵐ ω:Sphere8 ∂sphere8Measure,
 Tendsto (fun w:ℂ=>w*AdS5CFT4.Perturbative.Sphere.reducedContinuation (w-(n+1:ℕ)) (crossed n (cosCoord u ω)))
 (𝓝[≠] 0) (𝓝 ((angularResidue n (cosCoord u ω):ℝ):ℂ)):=by
 filter_upwards [generic_angle u hu n] with ω h
 exact actual_angular_pole n (cosCoord u ω) h

#print axioms angle_noatom
#print axioms generic_angle
#print axioms actual_residue_ae
end AdS5CFT4.Protected.StringPole
