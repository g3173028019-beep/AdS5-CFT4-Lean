import AdS5CFT4.Moduli.LLMCrossingSymmetry
import AdS5CFT4.Moduli.LLMEdgeScale
/-! True scale covariance of the entire classical binary crossing
field, not just its axial restriction. The checkerboard region is
invariant under every positive dilation. This gives the original
10d metric homothety at strictly positive height. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Crossing
open Real Set MeasureTheory
open scoped BigOperators

theorem dilation_color {a:ℝ}(ap:0<a)(p:ℂ):((a:ℂ)*p)∈black ↔ p∈black:=by
  change 0<((a:ℂ)*p).re*((a:ℂ)*p).im ↔ 0<p.re*p.im
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
  rw [show (a*p.re)*(a*p.im)=a^2*(p.re*p.im) by ring]
  exact mul_pos_iff_of_pos_left (sq_pos_of_pos ap)

theorem seen_dilation {a:ℝ}(ap:0<a)(p w:ℂ):
    ((a:ℂ)*p)∈seen black ((a:ℂ)*w) ↔ p∈seen black w:=by
  change (a:ℂ)*w-(a:ℂ)*p∈black ↔ w-p∈black
  rw [←mul_sub,dilation_color ap]

theorem scale_integral {a:ℝ}(ap:0<a)(w:ℂ)(f g:ℂ→ℝ)(c:ℝ)
    (H:∀p:ℂ,f ((a:ℂ)*p)=c*g p):
    (∫p in seen black ((a:ℂ)*w),f p)=a^2*c*(∫p in seen black w,g p):=by
  let h:ℂ→ℝ:=(seen black ((a:ℂ)*w)).indicator f
  have S:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℂ) h a (hR:=ap.le)
  simp only [Complex.finrank_real_complex,smul_eq_mul] at S
  have E0(p:ℂ):h (a•p)=c*((seen black w).indicator g p):=by
    unfold h
    rw [Complex.real_smul]
    by_cases P:p∈seen black w
    · simp [P,(seen_dilation ap p w).mpr P,H p]
    · have Q:((a:ℂ)*p)∉seen black ((a:ℂ)*w):=fun R=>P ((seen_dilation ap p w).mp R)
      simp [P,Q]
  simp_rw [E0,integral_const_mul,integral_indicator (seen_meas black_meas w)] at S
  unfold h at S
  rw [integral_indicator (seen_meas black_meas _)] at S
  field_simp [ap.ne'] at S
  linear_combination -S

theorem full_field_scaling {a y:ℝ}(ap:0<a)(yp:0<y)(w:ℂ):
    zfield black ((a:ℂ)*w) (a*y)=zfield black w y ∧
    HalfPlane.fieldX black ((a:ℂ)*w) (a*y)=HalfPlane.fieldX black w y/a ∧
    HalfPlane.fieldY black ((a:ℂ)*w) (a*y)=HalfPlane.fieldY black w y/a:=by
  constructor
  · unfold zfield filling
    rw [scale_integral ap w (K (a*y)) (K y) (1/a^2)
      (by intro p;rw [(HalfPlane.kernel_scale ap yp p).1];ring)]
    field_simp [ap.ne']
  constructor
  · unfold HalfPlane.fieldX
    rw [scale_integral ap w (fun p=>VX p.re p.im (a*y)) (fun p=>VX p.re p.im y) (1/a^3)
      (by intro p;rw [(HalfPlane.kernel_scale ap yp p).2.1];ring)]
    field_simp [ap.ne']
  · unfold HalfPlane.fieldY
    rw [scale_integral ap w (fun p=>VY p.re p.im (a*y)) (fun p=>VY p.re p.im y) (1/a^3)
      (by intro p;rw [(HalfPlane.kernel_scale ap yp p).2.2];ring)]
    field_simp [ap.ne']

open AdS5CFT4.Perturbative.Penrose in
def originalPair(w:ℂ)(y t x₁ x₂ dy T X₁ X₂ DY:ℝ)(u v U V:Four):ℝ:=
  HalfPlane.metricPair y (zfield black w y)
    (HalfPlane.fieldX black w y) (HalfPlane.fieldY black w y)
    t x₁ x₂ dy T X₁ X₂ DY u v U V

/-- Under the actual pullback x₁,x₂,y→a·(x₁,x₂,y), with time and angles
unchanged, every tangent pair of the original metric scales by a. -/
theorem metric_homothety {a y:ℝ}(ap:0<a)(yp:0<y)(w:ℂ)
    (t x₁ x₂ dy T X₁ X₂ DY:ℝ)(u v U V:AdS5CFT4.Perturbative.Penrose.Four):
    originalPair ((a:ℂ)*w) (a*y) t (a*x₁) (a*x₂) (a*dy)
      T (a*X₁) (a*X₂) (a*DY) u v U V=
      a*originalPair w y t x₁ x₂ dy T X₁ X₂ DY u v U V:=by
  let z:=zfield black w y
  have S:=full_field_scaling ap yp w
  unfold originalPair
  rw [S.1,S.2.1,S.2.2]
  have h:hInv (a*y) z=a*hInv y z:=by unfold hInv;ring
  have l:spherePlus (a*y) z=a*spherePlus y z:=by unfold spherePlus;ring
  have m:sphereMinus (a*y) z=a*sphereMinus y z:=by unfold sphereMinus;ring
  change HalfPlane.metricPair (a*y) z (HalfPlane.fieldX black w y/a) (HalfPlane.fieldY black w y/a) _ _ _ _ _ _ _ _ _ _ _ _=
    a*HalfPlane.metricPair y z (HalfPlane.fieldX black w y) (HalfPlane.fieldY black w y) t x₁ x₂ dy T X₁ X₂ DY u v U V
  unfold HalfPlane.metricPair
  rw [h,l,m]
  by_cases N:hInv y z=0
  · rw [N];simp
    field_simp [ap.ne'] <;>ring
  · field_simp [ap.ne',N] <;>ring

#print axioms full_field_scaling
#print axioms metric_homothety
end AdS5CFT4.Moduli.LLM.Crossing
