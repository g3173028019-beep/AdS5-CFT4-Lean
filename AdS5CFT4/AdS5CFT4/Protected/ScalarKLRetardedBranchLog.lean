import AdS5CFT4.Protected.ScalarKLRetardedSubtracted
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Independent literal lower-side complex logarithm branch,
including the integer-dimension UV logarithmic coefficient.
The complex log is not continuous across the negative real
axis; approaching from the chosen lower side is essential. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter
open scoped Topology
lemma pole_tendsto(s:ℝ):
    Tendsto (retPole s) (𝓝[>] 0) (𝓝 (-(s:ℂ))) :=by
  have H:Continuous (retPole s):=by unfold retPole;fun_prop
  have T:=H.continuousAt (x:=0) |>.tendsto |>.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa [retPole] using T
lemma lower_arg_limit(s:ℝ)(hs:0<s):
    Tendsto (fun e:ℝ=>(retPole s e).arg) (𝓝[>] 0) (𝓝 (-π)):=by
  have A:Tendsto (fun e:ℝ=>-retPole s e) (𝓝[>] 0) (𝓝 (s:ℂ)):=by simpa using (pole_tendsto s).neg
  have H:ContinuousAt Complex.arg (s:ℂ):=Complex.continuousAt_arg (Or.inl (by simpa using hs))
  have J:=H.tendsto.comp A
  rw [Complex.arg_ofReal_of_nonneg hs.le] at J
  have K:=J.sub_const π
  simp only [zero_sub] at K
  apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have A:(retPole s e).im<0:=by have E:0<e:=he;simp [retPole,Complex.mul_im,E]
  change (-retPole s e).arg-π=(retPole s e).arg
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg A]
  ring
lemma lower_log_limit(s:ℝ)(hs:0<s):
    Tendsto (fun e:ℝ=>Complex.log (retPole s e)) (𝓝[>] 0)
      (𝓝 ((Real.log s:ℂ)-Complex.I*(π:ℂ))):=by
  have H:= (pole_tendsto s).norm
  rw [norm_neg,Complex.norm_of_nonneg hs.le] at H
  have A:ContinuousAt Real.log s:=Real.continuousAt_log hs.ne'
  have J:=Complex.continuous_ofReal.continuousAt.tendsto.comp (A.tendsto.comp H)
  have K:=Complex.continuous_ofReal.continuousAt.tendsto.comp (lower_arg_limit s hs)
  have T:=J.add (K.mul_const Complex.I)
  simpa [Complex.log,sub_eq_add_neg,mul_comm] using T
def integerNonlocal(m:ℕ)(P:ℂ):ℂ:= -(-P)^m*Complex.log P
theorem integer_log_actual_branch(m:ℕ)(s:ℝ)(hs:0<s):
    Tendsto (fun e:ℝ=>(integerNonlocal m (retPole s e)).im) (𝓝[>] 0) (𝓝 (π*s^m)):=by
  have A:=((pole_tendsto s).neg.pow m).neg
  have H:=A.mul (lower_log_limit s hs)
  have J:=Complex.continuous_im.continuousAt.tendsto.comp H
  have E:(-(-(-(s:ℂ)))^m*((Real.log s:ℂ)-Complex.I*(π:ℂ))).im=π*s^m:=by
    simp [Complex.mul_im,Complex.mul_re,Complex.sub_im,←Complex.ofReal_pow,mul_comm]
  rw [E] at J
  exact J
#print axioms lower_log_limit
#print axioms integer_log_actual_branch
end AdS5CFT4.Protected.ScalarKL
