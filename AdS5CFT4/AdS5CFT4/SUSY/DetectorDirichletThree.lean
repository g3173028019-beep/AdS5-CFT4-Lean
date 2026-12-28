import AdS5CFT4.SUSY.ComplexBetaGlue

/-! # The real positive three-denominator parameter simplex
In logarithmic coordinates its unnormalized Mellin transform is a
product of three Gamma functions. The triangular translation has unit
Jacobian; all three exponents only require strictly positive real parts.
This will be used twice on the original one-loop box parameter graph. -/
open Real MeasureTheory Filter
noncomputable section
namespace AdS5CFT4.SUSY.DetectorDirichlet
open BetaContour ComplexBeta
def shift (y:ℝ):=log (1+exp y)
def norm (x y:ℝ):=1+exp x+exp y
def ds (a b:ℂ)(s t:ℝ):=Complex.exp (a*s+b*t)/(norm s t:ℂ)
def triple (a b:ℂ):=Complex.Gamma a*Complex.Gamma b*Complex.Gamma (1-a-b)
theorem Zpos (s t:ℝ):0<norm s t:=by unfold norm;positivity
theorem E (s:ℝ):exp (shift s)=1+exp s:=exp_log (by positivity)
theorem simpY (s:ℝ):Y s= -shift s:=by rw [Y,←sigmoid_neg,sigmoid_def,neg_neg,log_inv];rfl
theorem simpX (s:ℝ):X s=s-shift s:=by linarith only [logit s,simpY s]
theorem canon (a b:ℂ)(s:ℝ):L a b s=Complex.exp (a*s-(a+b)*shift s):=by
  unfold L;rw [simpY,simpX];push_cast;congr 1;ring

theorem factor (a b:ℂ)(u y:ℝ):ds a b (shift y+u) y=L a (1-a) u*L b (1-a-b) y:=by
  have Z:norm (shift y+u) y=exp (shift y+shift u):=by unfold norm;rw [exp_add,exp_add,E,E];ring
  unfold ds;rw [canon,canon,Z,Complex.ofReal_exp,div_eq_mul_inv,←Complex.exp_neg,←Complex.exp_add,←Complex.exp_add]
  congr 1;push_cast;ring

theorem slice (a b:ℂ)(p:0<a.re)(q:0<(1-a).re)(y:ℝ):
    (∫s:ℝ,ds a b s y)=ratio a (1-a)*L b (1-a-b) y:=by
  rw [←integral_add_left_eq_self (shift y) (μ:=volume) (f:=fun s:ℝ↦ds a b s y)]
  simp_rw [factor];rw [integral_mul_const,euler p q]

theorem slice_norm (a b:ℂ)(y:ℝ):
    (∫s:ℝ,‖ds a b s y‖)=(∫s:ℝ,‖L a (1-a) s‖)*‖L b (1-a-b) y‖:=by
  rw [←integral_add_left_eq_self (shift y) (μ:=volume) (f:=fun s:ℝ↦‖ds a b s y‖)]
  simp_rw [factor,norm_mul];rw [integral_mul_const]

theorem positivity {a b:ℂ}(p:0<a.re)(q:0<b.re)(h:0<(1-a-b).re):0<(1-a).re:=by
  simp [Complex.sub_re] at *;linarith

theorem continuous_ds (a b:ℂ):Continuous (fun w:ℝ×ℝ↦ds a b w.2 w.1):=by
  unfold ds norm;fun_prop (disch:=intro w;apply Complex.ofReal_ne_zero.mpr;positivity)

theorem joint_int {a b:ℂ}(p:0<a.re)(q:0<b.re)(h:0<(1-a-b).re):
    Integrable (fun w:ℝ×ℝ↦ds a b w.2 w.1):=by
  apply (integrable_prod_iff (continuous_ds a b).aestronglyMeasurable).mpr
  have B:=intL p (positivity p q h)
  refine ⟨Eventually.of_forall fun y↦?_,?_⟩
  · have H:(fun s:ℝ↦ds a b (shift y+s) y)=fun s↦L a (1-a) s*L b (1-a-b) y:=funext (fun s↦factor a b s y)
    have U:Integrable (fun s:ℝ↦ds a b (shift y+s) y):=by rw [H];apply B.mul_const
    apply ((measurePreserving_add_left (volume:Measure ℝ) (shift y)).integrable_comp (g:=fun s:ℝ↦ds a b s y) ?_).mp U
    exact ((continuous_ds a b).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · apply ((intL q h).norm.const_mul (∫s:ℝ,‖L a (1-a) s‖)).congr;filter_upwards with y;exact (slice_norm a b y).symm

theorem dirichlet {a b:ℂ}(p:0<a.re)(q:0<b.re)(h:0<(1-a-b).re):
    (∫w:ℝ×ℝ,ds a b w.2 w.1)=triple a b:=by
  change (∫w:ℝ×ℝ,ds a b w.2 w.1 ∂volume.prod volume)=_
  rw [integral_prod _ (joint_int p q h)]
  simp_rw [slice a b p (positivity p q h)];rw [integral_const_mul,euler q h]
  unfold ratio triple
  rw [show a+(1-a)=1 by ring,show b+(1-a-b)=1-a by ring,Complex.Gamma_one]
  field_simp [Complex.Gamma_ne_zero_of_re_pos (positivity p q h)] <;>ring

#print axioms joint_int
#print axioms dirichlet
end AdS5CFT4.SUSY.DetectorDirichlet
