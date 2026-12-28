import AdS5CFT4.Perturbative.TorusGreenC111
/-! Exact two-dimensional momentum triangle identity for the
hyperbolic Laplacian of the genuine three-edge Green summand.
It regroups the derivative into pair terms with absolutely
convergent |p|^-3 |q|^-3 majorants (rather than divergent
individual C_{2,2,-1} sums). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex

def momentumDot(a b:ℂ):ℝ:=a.re*b.re+a.im*b.im
def momentumNorm2(a:ℂ):ℝ:=a.re^2+a.im^2
def gradientDot(a b:ℂ):ℝ:=
  4*a.re*a.im*b.re*b.im+(a.re^2-a.im^2)*(b.re^2-b.im^2)

theorem momentumNorm2_eq(a:ℂ):momentumNorm2 a=‖a‖^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold momentumNorm2
  ring

theorem momentumNorm2_pos(a:ℂ)(h:a≠0):0<momentumNorm2 a:=by
  rw [momentumNorm2_eq]
  exact pow_pos (norm_pos_iff.mpr h) _

theorem gradientDot_identity(a b:ℂ):
    gradientDot a b=2*(momentumDot a b)^2-momentumNorm2 a*momentumNorm2 b:=by
  unfold gradientDot momentumDot momentumNorm2
  ring

theorem dot_bound(a b:ℂ):|momentumDot a b|≤‖a‖*‖b‖:=by
  have H:momentumDot a b=(a*star b).re:=by
    simp [momentumDot,Complex.mul_re,Complex.star_def]
  rw [H]
  exact (Complex.abs_re_le_norm _).trans (by simp [norm_mul])

def pairTerm(a b:ℂ):ℝ:=momentumDot a b/(momentumNorm2 a^2*momentumNorm2 b^2)

theorem pairTerm_bound(a b:ℂ):
    |pairTerm a b|≤(‖a‖^3)⁻¹*(‖b‖^3)⁻¹:=by
  by_cases ha:a=0
  · simp [ha,pairTerm,momentumDot,momentumNorm2]
  by_cases hb:b=0
  · simp [hb,pairTerm,momentumDot,momentumNorm2]
  have A:0<‖a‖:=norm_pos_iff.mpr ha
  have B:0<‖b‖:=norm_pos_iff.mpr hb
  unfold pairTerm
  rw [abs_div,momentumNorm2_eq,momentumNorm2_eq,
    abs_of_nonneg (show 0≤(‖a‖^2)^2*(‖b‖^2)^2 by positivity)]
  calc
    _≤‖a‖*‖b‖/((‖a‖^2)^2*(‖b‖^2)^2):=div_le_div_of_nonneg_right (dot_bound a b) (by positivity)
    _=_:=by field_simp [A.ne',B.ne'] <;> ring

theorem triangle_gradient_pair(a b c:ℂ)(h:a+b+c=0)(ha:a≠0)(hb:b≠0)(hc:c≠0):
    gradientDot a b/(momentumNorm2 a^2*momentumNorm2 b^2*momentumNorm2 c)+
    gradientDot b c/(momentumNorm2 b^2*momentumNorm2 c^2*momentumNorm2 a)+
    gradientDot c a/(momentumNorm2 c^2*momentumNorm2 a^2*momentumNorm2 b)=
      pairTerm a b+pairTerm b c+pairTerm c a:=by
  have A:momentumNorm2 a≠0:=(momentumNorm2_pos a ha).ne'
  have B:momentumNorm2 b≠0:=(momentumNorm2_pos b hb).ne'
  have C:momentumNorm2 c≠0:=(momentumNorm2_pos c hc).ne'
  unfold pairTerm
  field_simp [A,B,C]
  have E:c=-(a+b):=eq_neg_of_add_eq_zero_right h
  subst c
  simp only [gradientDot,momentumDot,momentumNorm2,Complex.neg_re,Complex.neg_im,
    Complex.add_re,Complex.add_im]
  ring

theorem pairTerm_neg_left(a b:ℂ):pairTerm (-a) b= -pairTerm a b:=by
  unfold pairTerm momentumDot momentumNorm2
  simp only [Complex.neg_re,Complex.neg_im,neg_sq,neg_mul]
  rw [←neg_add,neg_div]

theorem pairTerm_neg_diag(a:ℂ):pairTerm a (-a)= -(‖a‖^6)⁻¹:=by
  by_cases h:a=0
  · simp [h,pairTerm,momentumDot,momentumNorm2]
  have A:‖a‖≠0:=(norm_ne_zero_iff.mpr h)
  have H:momentumDot a (-a)= -momentumNorm2 a:=by
    unfold momentumDot momentumNorm2
    simp only [Complex.neg_re,Complex.neg_im]
    ring
  unfold pairTerm
  rw [H]
  simp only [momentumNorm2_eq,norm_neg]
  field_simp [A] <;> ring

#print axioms triangle_gradient_pair
#print axioms pairTerm_bound
end AdS5CFT4.Perturbative.Torus
