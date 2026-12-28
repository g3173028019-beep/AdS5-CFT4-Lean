import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

/-! Removability of a continuous no-jump gluing across a real
segment. The actual Morera test is proved by splitting each
rectangle at Im=0 and exactly cancelling the common edge,
rather than treating the segment as a countable exceptional set. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex MeasureTheory Set Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def halfRectIntegral(f:ℂ→ℂ)(a b l r:ℝ):ℂ:=
    (∫ x:ℝ in a..b,f (x+l*I))-(∫ x:ℝ in a..b,f (x+r*I))+
      I*(∫ y:ℝ in l..r,f (b+y*I))-I*(∫ y:ℝ in l..r,f (a+y*I))

theorem half_rect_no_axis(f:ℂ→ℂ)(C:Continuous f)(H:∀z,z.im≠0→DifferentiableAt ℂ f z)
    (a b l r:ℝ)(A:(0≤l∧0≤r)∨(l≤0∧r≤0)):
    halfRectIntegral f a b l r=0:=by
  have D:DifferentiableOn ℂ f (Ioo (min a b) (max a b) ×ℂ Ioo (min l r) (max l r)):=by
    intro z Z
    apply (H z ?_).differentiableWithinAt
    have V:z.im∈Ioo (min l r) (max l r):=Z.2
    rcases A with A|A
    · exact (lt_of_le_of_lt (le_min A.1 A.2) V.1).ne'
    · exact (lt_of_lt_of_le V.2 (max_le A.1 A.2)).ne
  have E:=Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f (⟨a,l⟩:ℂ) (⟨b,r⟩:ℂ) C.continuousOn D
  exact E

theorem half_rect_split(f:ℂ→ℂ)(C:Continuous f)(a b l r m:ℝ):
    halfRectIntegral f a b l r=halfRectIntegral f a b l m+halfRectIntegral f a b m r:=by
  have E(x:ℝ):Continuous (fun y:ℝ=>f ((x:ℂ)+y*I)):=C.comp (by fun_prop)
  have J:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((E b).intervalIntegrable l m) ((E b).intervalIntegrable m r)
  have K:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((E a).intervalIntegrable l m) ((E a).intervalIntegrable m r)
  unfold halfRectIntegral
  linear_combination I*K-I*J

theorem full_rect_no_jump(f:ℂ→ℂ)(C:Continuous f)(H:∀z,z.im≠0→DifferentiableAt ℂ f z)
    (a b l r:ℝ):halfRectIntegral f a b l r=0:=by
  by_cases A:0≤l
  · by_cases B:0≤r
    · exact half_rect_no_axis f C H a b l r (Or.inl ⟨A,B⟩)
    · rw [half_rect_split f C a b l r 0,
        half_rect_no_axis f C H a b l 0 (Or.inl ⟨A,le_rfl⟩),
        half_rect_no_axis f C H a b 0 r (Or.inr ⟨le_rfl,le_of_not_ge B⟩),add_zero]
  · by_cases B:r≤0
    · exact half_rect_no_axis f C H a b l r (Or.inr ⟨le_of_not_ge A,B⟩)
    · rw [half_rect_split f C a b l r 0,
        half_rect_no_axis f C H a b l 0 (Or.inr ⟨le_of_not_ge A,le_rfl⟩),
        half_rect_no_axis f C H a b 0 r (Or.inl ⟨le_rfl,le_of_not_ge B⟩),add_zero]

theorem no_jump_entire(f:ℂ→ℂ)(C:Continuous f)(H:∀z,z.im≠0→DifferentiableAt ℂ f z):
    Differentiable ℂ f:=by
  have A:Complex.IsConservativeOn f univ:=by
    intro z w _
    apply eq_neg_iff_add_eq_zero.mpr
    rw [Complex.wedgeIntegral_add_wedgeIntegral_eq]
    exact full_rect_no_jump f C H z.re w.re z.im w.im
  have L: DifferentiableOn ℂ f univ:=
    (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).mp
      ⟨A,C.continuousOn⟩
  exact differentiableOn_univ.mp L

#print axioms full_rect_no_jump
#print axioms no_jump_entire
end AdS5CFT4.Perturbative.QSC.Omega
