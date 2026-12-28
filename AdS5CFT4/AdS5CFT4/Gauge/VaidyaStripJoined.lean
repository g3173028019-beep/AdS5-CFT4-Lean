import AdS5CFT4.Gauge.VaidyaStripSegments
import AdS5CFT4.Gauge.VaidyaStripCorner
/-! The actual original two-patch induced HRT area with glued shell
contact at v=0. Independent affine variations agree at the contact
and fix both outer endpoints. Stationarity of these two compatible
original-area probes supplies the canonical momentum equality;
the earlier exact corner computation produces radial refraction and
time-momentum jump. No HRT global minimization or existence asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real Set Filter MeasureTheory
open scoped Topology Interval
structure Joined (L m₀ m₁ a b:ℝ) where
  before : Segment L m₀ a 0
  after : Segment L m₁ 0 b
  past : a<0
  future : 0<b
  contactX : before.X 0=after.X 0
  contactR : before.R 0=after.R 0
namespace Joined
variable {L m₀ m₁ a b:ℝ}
def originalVariation (J:Joined L m₀ m₁ a b) (ξ ζ η:ℝ):ℝ:=
  (∫v in a..(0:ℝ),areaDensity L (fun _=>m₀) (testCoord J.before.X (-a⁻¹) 1 ξ η)
      (testCoord J.before.R (-a⁻¹) 1 ζ η) (worldPoint v))+
  (∫v in (0:ℝ)..b,areaDensity L (fun _=>m₁) (testCoord J.after.X (-b⁻¹) 1 ξ η)
      (testCoord J.after.R (-b⁻¹) 1 ζ η) (worldPoint v))
def Tame (J:Joined L m₀ m₁ a b) (ξ ζ:ℝ):Prop:=
  Nonempty (J.before.AdmissibleTest (-a⁻¹) 1 ξ ζ) ∧
  Nonempty (J.after.AdmissibleTest (-b⁻¹) 1 ξ ζ)
theorem pins_and_contact (J:Joined L m₀ m₁ a b) (ξ ζ η:ℝ):
    testCoord J.before.X (-a⁻¹) 1 ξ η a=J.before.X a ∧
    testCoord J.before.R (-a⁻¹) 1 ζ η a=J.before.R a ∧
    testCoord J.after.X (-b⁻¹) 1 ξ η b=J.after.X b ∧
    testCoord J.after.R (-b⁻¹) 1 ζ η b=J.after.R b ∧
    testCoord J.before.X (-a⁻¹) 1 ξ η 0=testCoord J.after.X (-b⁻¹) 1 ξ η 0 ∧
    testCoord J.before.R (-a⁻¹) 1 ζ η 0=testCoord J.after.R (-b⁻¹) 1 ζ η 0:=by
  simp [testCoord,basis,J.past.ne,J.future.ne',J.contactX,J.contactR]
def cornerForm (J:Joined L m₀ m₁ a b) (ξ ζ:ℝ):ℝ:=
  (pX L m₀ (J.before.R 0) (J.before.u 0) (J.before.w 0)-
   pX L m₁ (J.before.R 0) (J.after.u 0) (J.after.w 0))*ξ+
  (pR L m₀ (J.before.R 0) (J.before.u 0) (J.before.w 0)-
   pR L m₁ (J.before.R 0) (J.after.u 0) (J.after.w 0))*ζ
theorem true_joined_derivative (J:Joined L m₀ m₁ a b) (ξ ζ:ℝ) (H:J.Tame ξ ζ):
    HasDerivAt (J.originalVariation ξ ζ) (J.cornerForm ξ ζ) 0:=by
  obtain ⟨⟨A⟩,⟨B⟩⟩:=H
  apply ((J.before.endpoint_original_area_jet A).fun_add (J.after.endpoint_original_area_jet B)).congr_deriv
  simp [Segment.current,basis,J.past.ne,J.future.ne',cornerForm,J.contactR]
  ring
theorem stationary_momentum (J:Joined L m₀ m₁ a b) (X:J.Tame 1 0) (R:J.Tame 0 1)
    (SX:HasDerivAt (J.originalVariation 1 0) 0 0) (SR:HasDerivAt (J.originalVariation 0 1) 0 0):
    pX L m₁ (J.before.R 0) (J.after.u 0) (J.after.w 0)=pX L m₀ (J.before.R 0) (J.before.u 0) (J.before.w 0) ∧
    pR L m₁ (J.before.R 0) (J.after.u 0) (J.after.w 0)=pR L m₀ (J.before.R 0) (J.before.u 0) (J.before.w 0):=by
  have H:=(J.true_joined_derivative 1 0 X).unique SX
  have K:=(J.true_joined_derivative 0 1 R).unique SR
  simp [cornerForm] at H K
  exact ⟨(sub_eq_zero.mp H).symm,(sub_eq_zero.mp K).symm⟩
theorem true_shell_stationarity (J:Joined L m₀ m₁ a b) (X:J.Tame 1 0) (R:J.Tame 0 1)
    (SX:HasDerivAt (J.originalVariation 1 0) 0 0) (SR:HasDerivAt (J.originalVariation 0 1) 0 0):
    J.after.u 0=J.before.u 0 ∧
    J.after.w 0=refractedR L m₀ m₁ (J.before.R 0) (J.before.w 0) ∧
    pV L m₁ (J.before.R 0) (J.after.u 0) (J.after.w 0)-
      pV L m₀ (J.before.R 0) (J.before.u 0) (J.before.w 0)=
      forceM L m₀ (J.before.R 0) (J.before.u 0) (J.before.w 0)*(m₁-m₀):=by
  have V:(0:ℝ)∈Icc a 0:=⟨J.past.le,le_rfl⟩
  have W:(0:ℝ)∈Icc 0 b:=⟨le_rfl,J.future.le⟩
  have rp:=J.before.R_pos 0 V
  have Q:=J.before.spacelike 0 V
  have Q1:=J.after.spacelike 0 W
  rw [←J.contactR] at Q1
  obtain ⟨MX,MR⟩:=J.stationary_momentum X R SX SR
  have E:=(corner_refraction_iff J.before.length_pos rp Q Q1).mp ⟨MX,MR⟩
  exact ⟨E.1,E.2,shell_time_momentum_jump J.before.length_pos rp Q Q1 MX MR⟩
end Joined
#print axioms Joined.true_joined_derivative
#print axioms Joined.true_shell_stationarity
end AdS5CFT4.Gauge.Vaidya.Strip
