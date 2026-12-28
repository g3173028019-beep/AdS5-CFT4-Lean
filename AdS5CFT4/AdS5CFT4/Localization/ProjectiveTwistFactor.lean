import AdS5CFT4.Localization.ProjectiveCrosscapKernel
/-! The charge-conjugation twisted RP^4 Cartan kernel of
arXiv:2610.28725 Eq.(6.28), in regular real signed eigenvalues.
For ε=+1 the original factor is 2a coth(πa); for ε=−1 it
is 2a tanh(πa).  Pull the a² out of the latter and extend
both residual factors continuously through zero. The Gaussian
weak limit then has even/odd parity Weyl weight, respectively.
The original localization/zero-instanton contour is physical input. -/
noncomputable section
open Real Finset
namespace AdS5CFT4.Localization.ProjectiveTwist
open ProjectiveCrosscap (q q_pos q_zero q_at q_cont q_bound sinh_exp cosh_exp)
def kernel(a:ℝ):ℝ:=q a*cosh (π*a)
def residual(e:Bool)(a:ℝ):ℝ:=if e then (kernel a)⁻¹ else 4*kernel a
def weight(e:Bool)(a:ℝ):ℝ:=(a^(2*(if e then 1 else 0:ℕ)))*residual e a
theorem kernel_pos(a:ℝ):0<kernel a:=mul_pos (q_pos _) (cosh_pos _)
theorem residual_pos(e:Bool)(a:ℝ):0<residual e a:=by
  unfold residual;split
  · exact inv_pos.mpr (kernel_pos a)
  · exact mul_pos (by norm_num) (kernel_pos a)
theorem residual_zero(e:Bool):residual e 0=if e then 2*π else 2/π:=by
  unfold residual kernel
  rw [q_zero,mul_zero,cosh_zero,mul_one]
  cases e <;> simp <;> field_simp <;> norm_num
theorem kernel_cont:Continuous kernel:=q_cont.mul (by fun_prop)
theorem residual_cont(e:Bool):Continuous (residual e):=by
  unfold residual;split
  · exact kernel_cont.inv₀ (fun a↦(kernel_pos a).ne')
  · exact continuous_const.mul kernel_cont
theorem original_factor(e:Bool){a:ℝ}(A:a≠0):
    weight e a=if e then 2*a*tanh (π*a) else 2*a*(cosh (π*a)/sinh (π*a)):=by
  have S:sinh (π*a)≠0:=by rw [sinh_ne_zero];exact mul_ne_zero pi_ne_zero A
  unfold weight residual kernel
  rw [q_at A,tanh_eq_sinh_div_cosh]
  cases e <;> simp <;> field_simp [S,A,(cosh_pos (π*a)).ne'] <;> ring
theorem plus_bound(a:ℝ):residual false a≤(2/π)*exp (π*|a|):=by
  change 4*(q a*cosh (π*a))≤_
  have H:=mul_le_mul (q_bound a) (cosh_exp (π*a)) (cosh_pos _).le (by positivity)
  rw [abs_mul,abs_of_pos pi_pos] at H
  calc
    _≤4*((2*π)⁻¹*exp (π*|a|)):=mul_le_mul_of_nonneg_left H (by norm_num)
    _=_:=by field_simp <;> norm_num
theorem minus_bound(a:ℝ):residual true a≤(2*π)*exp (π*|a|):=by
  by_cases A:a=0
  · simp [A,residual_zero]
  change (kernel a)⁻¹≤_
  rw [←abs_of_pos (inv_pos.mpr (kernel_pos a)),kernel,q_at A] 
  rw [abs_inv,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_of_pos (cosh_pos _)]
  have H:=sinh_exp (π*a)
  rw [abs_mul,abs_of_pos pi_pos] at H
  have J : 0 < |a| := abs_pos.mpr A
  have K:1≤cosh (π*a):=one_le_cosh _
  have U : 0 < |sinh (π*a)| :=abs_pos.mpr (by rw [sinh_ne_zero];exact mul_ne_zero pi_ne_zero A)
  calc
    _=(cosh (π*a))⁻¹*(2*|sinh (π*a)|/|a|):=by field_simp [J.ne',U.ne',(cosh_pos _).ne']
    _≤1*(2*|sinh (π*a)|/|a|):=mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ K) (by positivity)
    _≤1*(2*(π * |a| * exp (π*|a|))/|a|):=by gcongr
    _=_:=by field_simp <;> norm_num
theorem uniform_bound(e:Bool)(a:ℝ):residual e a≤residual e 0*exp (π*|a|):=by
  cases e
  · simpa [residual_zero] using plus_bound a
  · simpa [residual_zero] using minus_bound a
#print axioms original_factor
#print axioms uniform_bound
end AdS5CFT4.Localization.ProjectiveTwist
