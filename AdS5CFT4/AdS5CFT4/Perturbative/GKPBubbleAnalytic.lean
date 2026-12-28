import AdS5CFT4.Perturbative.GKPBubbleMomentum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Actual complex-invariant continuation of the equal-mass
Feynman parameter integral on the open half-plane Re z>-4m.
The compact integration interval stays uniformly away from
the moving denominator zero locally. Holomorphy is proved
by dominated complex differentiation; the Euclidean
agreement is the original measured momentum result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKPBubble
open Real Set MeasureTheory Filter Metric
open scoped Topology

abbrev window:Measure ℝ:=volume.restrict (Ioo (0:ℝ) 1)

def frac(x:ℝ):ℝ:=x*(1-x)
def cden(m:ℝ)(z:ℂ)(x:ℝ):ℂ:=(m:ℂ)+(frac x:ℂ)*z
def ckernel(m:ℝ)(z:ℂ)(x:ℝ):ℂ:=(cden m z x)⁻¹
def cjet(m:ℝ)(z:ℂ)(x:ℝ):ℂ:= -(frac x:ℂ)/(cden m z x)^2

def halfPlane(m:ℝ):Set ℂ:={z | -4*m<z.re}
def cBubble(m:ℝ)(z:ℂ):ℂ:=(1/(4*π):ℝ) * (∫x:ℝ,ckernel m z x ∂window)

theorem frac_bounds {x:ℝ}(X:x∈Ioo (0:ℝ) 1):0 ≤ frac x ∧ frac x≤ 1/4:=by
  constructor
  · unfold frac;exact mul_nonneg X.1.le (sub_nonneg.mpr X.2.le)
  · unfold frac;nlinarith [sq_nonneg (x-1/2)]

theorem local_real_lower {m d:ℝ}{z w:ℂ}(M:0< m)(D:0< d)(H:d≤ m/2)
    (J:d≤ (4*m+z.re)/8)(W:w∈ball z d){x:ℝ}(X:x∈Ioo (0:ℝ) 1):
    d≤ (cden m w x).re:=by
  have W':|w.re-z.re|<d:=by
    have K:‖w-z‖<d:=by simpa [mem_ball,dist_eq_norm] using W
    have L:|w.re-z.re|≤ ‖w-z‖:=by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w-z)
    exact L.trans_lt K
  have E:z.re-d<w.re:=by linarith [(abs_lt.mp W').1]
  have F:=frac_bounds X
  simp only [cden,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases P:0 ≤ w.re
  · nlinarith [mul_nonneg F.1 P]
  · have K:=mul_le_mul_of_nonpos_right F.2 (le_of_not_ge P)
    linarith

theorem local_norm_lower {m d:ℝ}{z w:ℂ}(M:0< m)(D:0< d)(H:d≤ m/2)
    (J:d≤ (4*m+z.re)/8)(W:w∈ball z d){x:ℝ}(X:x∈Ioo (0:ℝ) 1):
    d≤ ‖cden m w x‖:=by
  have E:=local_real_lower M D H J W X
  exact E.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem ckernel_measurable(m:ℝ)(z:ℂ):Measurable (ckernel m z):=by
  unfold ckernel cden frac;fun_prop

theorem cjet_measurable(m:ℝ)(z:ℂ):Measurable (cjet m z):=by
  unfold cjet cden frac;fun_prop

theorem ckernel_derivative(m:ℝ)(z:ℂ)(x:ℝ)(P:cden m z x≠0):
    HasDerivAt (fun w=>ckernel m w x) (cjet m z x) z:=by
  have H:HasDerivAt (fun w=>cden m w x) (frac x:ℂ) z:=by
    convert ((hasDerivAt_id' z).const_mul (frac x:ℂ)).const_add (m:ℂ) using 1
    all_goals (simp [cden] <;> ring)
  exact H.inv P

theorem measured_derivative {m:ℝ}(M:0< m)(z:ℂ)(Z:z∈halfPlane m):
    Integrable (cjet m z) window ∧
    HasDerivAt (fun w=>∫x:ℝ,ckernel m w x ∂window) (∫x:ℝ,cjet m z x ∂window) z:=by
  let d:=min (m/2) ((4*m+z.re)/8)
  have Z':-4*m<z.re:=Z
  have D:0< d:=lt_min (by positivity) (by linarith)
  have H:d≤ m/2:=min_le_left _ _
  have J:d≤ (4*m+z.re)/8:=min_le_right _ _
  have fin:(volume:Measure ℝ) (Ioo 0 1)≠⊤:=by rw [Real.volume_Ioo];norm_num
  have I:Integrable (ckernel m z) window:=by
    have C:Integrable (fun _:ℝ=>1/d) window:=integrableOn_const fin
    apply C.mono' (ckernel_measurable m z).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X
    have K:=local_norm_lower M D H J (mem_ball_self D) X
    rw [ckernel,norm_inv,←one_div]
    exact one_div_le_one_div_of_le D K
  have B:Integrable (fun _:ℝ=>1/d^2) window:=integrableOn_const fin
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun w=>ckernel m w)
    (F':=fun w=>cjet m w) (bound:=fun _:ℝ=>1/d^2)
    (ball_mem_nhds z D) (Eventually.of_forall (fun w=>(ckernel_measurable m w).aestronglyMeasurable))
    I (cjet_measurable m z).aestronglyMeasurable ?_ B ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X w W
    have K:=local_norm_lower M D H J W X
    have P:0 < ‖cden m w x‖:=D.trans_le K
    rw [cjet,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (frac_bounds X).1,norm_pow]
    calc
      _≤ 1/‖cden m w x‖^2:=div_le_div_of_nonneg_right (by linarith [(frac_bounds X).2]) (by positivity)
      _≤ 1/d^2:=one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ D.le K 2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x X w W
    have K:=local_norm_lower M D H J W X
    exact ckernel_derivative m w x (norm_pos_iff.mp (D.trans_le K))

theorem cBubble_holomorphic {m:ℝ}(M:0< m):AnalyticOnNhd ℂ (cBubble m) (halfPlane m):=by
  apply DifferentiableOn.analyticOnNhd
  · intro z Z
    unfold cBubble
    exact (((measured_derivative M z Z).2.const_mul ((1/(4*π):ℝ):ℂ)).differentiableAt).differentiableWithinAt
  · exact isOpen_lt continuous_const Complex.continuous_re

theorem real_parameter(m z:ℝ):cBubble m (z:ℂ)=(parameterBubble m m z:ℂ):=by
  have H(x:ℝ):ckernel m (z:ℂ) x=((1/massDen m m z x:ℝ):ℂ):=by
    unfold ckernel cden massDen affine frac
    push_cast
    simp only [one_div]
    congr 1;ring
  unfold cBubble parameterBubble
  simp_rw [H]
  have E:(∫x:ℝ,((1/massDen m m z x:ℝ):ℂ) ∂window)=
    ((∫x:ℝ,1/massDen m m z x ∂window:ℝ):ℂ):=integral_ofReal
  rw [E]
  push_cast <;> rfl

theorem original_euclidean {m:ℝ}(M:0< m)(p:ℂ):
    cBubble m ((‖p‖^2:ℝ):ℂ)=(momentumBubble m m p:ℂ):=by
  rw [real_parameter,actual_momentum_bubble M M]

#print axioms measured_derivative
#print axioms cBubble_holomorphic
#print axioms original_euclidean
end AdS5CFT4.Perturbative.GKPBubble
