import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
/-! Actual disk chart of the thermal half-period strip
|Im z|<β/4: the logarithm is evaluated only in the right half-plane,
so its derivative and its imaginary range refer to the same branch. -/
noncomputable section
open Complex Set Metric
namespace AdS5CFT4.SUSY.OTOC
set_option backward.isDefEq.respectTransparency false

def cayley(w:ℂ):ℂ:=(1+w)/(1-w)

lemma cayley_den {w:ℂ}(h:‖w‖<1):1-w≠0:=by
  intro he
  have H:w=1:=by linear_combination -he
  simp [H] at h

theorem cayley_right {w:ℂ}(h:‖w‖<1):0<(cayley w).re:=by
  have H:Complex.normSq w<1:=by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hd:0<Complex.normSq (1-w):=by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (cayley_den h))
  unfold cayley
  rw [Complex.div_re,←add_div]
  apply div_pos _ hd
  simp only [add_re,sub_re,add_im,sub_im,one_re,one_im]
  rw [Complex.normSq_apply] at H
  nlinarith

lemma cayley_diff {w:ℂ}(h:‖w‖<1):DifferentiableAt ℂ cayley w:=by
  have H:=((hasDerivAt_id' w).const_add (1:ℂ)).div
    ((hasDerivAt_id' w).const_sub (1:ℂ)) (cayley_den h)
  exact H.differentiableAt

lemma cayley_zero : cayley 0=1:=by simp [cayley]
lemma cayley_deriv_zero:HasDerivAt cayley 2 0:=by
  unfold cayley
  convert ((hasDerivAt_id' (0:ℂ)).const_add (1:ℂ)).div
    ((hasDerivAt_id' (0:ℂ)).const_sub (1:ℂ))
    (by norm_num : 1-(0:ℂ)≠0) using 1 <;>norm_num

def stripChart(β t:ℝ)(w:ℂ):ℂ:=
  (t:ℂ)+((β/(2*Real.pi):ℝ):ℂ)*Complex.log (cayley w)

theorem chart_im_bound {β:ℝ}(hb:0<β)(t:ℝ){w:ℂ}(h:‖w‖<1):
    |(stripChart β t w).im|<β/4:=by
  have hp:=cayley_right h
  have H:|Complex.arg (cayley w)|<Real.pi/2:=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)
  have hc:0<β/(2*Real.pi):=by positivity
  unfold stripChart
  simp only [add_im,ofReal_im,zero_add,Complex.mul_im,ofReal_re,mul_zero,zero_mul,add_zero,
    Complex.log_im,abs_mul,abs_of_pos hc]
  calc
    β/(2*Real.pi)*|arg (cayley w)|<β/(2*Real.pi)*(Real.pi/2):=mul_lt_mul_of_pos_left H hc
    _=β/4:=by field_simp [Real.pi_ne_zero];ring

theorem chart_diff(β t:ℝ){w:ℂ}(h:‖w‖<1):DifferentiableAt ℂ (stripChart β t) w:=by
  unfold stripChart
  have H:(cayley w)∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (cayley_right h))
  exact (((Complex.differentiableAt_log H).comp w (cayley_diff h)).const_mul
    ((β/(2*Real.pi):ℝ):ℂ)).const_add (t:ℂ)

lemma chart_zero(β t:ℝ):stripChart β t 0=t:=by simp [stripChart,cayley_zero]
theorem chart_deriv_zero(β t:ℝ):
    HasDerivAt (stripChart β t) ((β/Real.pi:ℝ):ℂ) 0:=by
  have H:HasDerivAt Complex.log 1 (cayley 0):=by
    rw [cayley_zero]
    simpa using Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have G:=H.comp 0 cayley_deriv_zero
  unfold stripChart
  convert (G.const_mul ((β/(2*Real.pi):ℝ):ℂ)).const_add (t:ℂ) using 1
  norm_num
  push_cast
  ring

#print axioms chart_im_bound
#print axioms chart_diff
#print axioms chart_deriv_zero
end AdS5CFT4.SUSY.OTOC
