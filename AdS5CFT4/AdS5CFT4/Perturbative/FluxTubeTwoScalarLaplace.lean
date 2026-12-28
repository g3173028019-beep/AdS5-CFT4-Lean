import AdS5CFT4.Perturbative.FluxTubeTwoScalarTanh
import AdS5CFT4.Perturbative.BFKLSpectralPeriods
/-! Actual convergent sine Laplace transform of the rational
rapidity-difference factor in BSV III Eq.(54), not a formal
Fourier ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Set Filter

theorem damped_sin {a:ℝ}(A:0<a)(w:ℝ):
    IntegrableOn (fun t=>exp (-a*t)*sin (w*t)) (Ioi 0) ∧
    (∫t in Ioi (0:ℝ),exp (-a*t)*sin (w*t))=w/(a^2+w^2):=by
  let z:ℂ:= -(a:ℂ)+Complex.I*w
  have R:z.re<0:=by simpa [z,Complex.mul_re] using neg_lt_zero.mpr A
  have G:=integrableOn_exp_mul_complex_Ioi R 0
  have X(t:ℝ):(Complex.exp (z*t)).im=exp (-a*t)*sin (w*t):=by
    rw [Complex.exp_im];simp [z,Complex.mul_re,Complex.mul_im]
  refine ⟨G.im.congr (Filter.Eventually.of_forall X),?_⟩
  simp_rw [←X]
  change (∫t:ℝ in Ioi 0,RCLike.im (Complex.exp (z*(t:ℂ))))=_
  rw [integral_im G,integral_exp_mul_complex_Ioi R]
  simp [z,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv]

def pairKernel(d:ℝ):ℝ:=d/((d^2+1)*(d^2+4))
def laplaceDiff(t:ℝ):ℝ:=exp (-t)-exp (-2*t)

theorem laplaceDiff_nonneg {t:ℝ}(ht:0≤t):0≤laplaceDiff t:=by
  unfold laplaceDiff
  exact sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

theorem laplaceDiff_L1:IntegrableOn laplaceDiff (Ioi (0:ℝ)):=by
  unfold laplaceDiff
  have A:=integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) 0
  have B:=integrableOn_exp_mul_Ioi (a:=(-2:ℝ)) (by norm_num) 0
  change IntegrableOn ((fun t:ℝ=>exp (-t))-(fun t=>exp (-2*t))) (Ioi 0)
  simpa only [neg_one_mul] using A.sub B

theorem laplaceDiff_sin_L1(d:ℝ):
    IntegrableOn (fun t=>laplaceDiff t*sin (d*t)) (Ioi 0):=by
  apply laplaceDiff_L1.norm.mono' (by unfold laplaceDiff;fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem actual_pair_kernel(d:ℝ):
    pairKernel d=(1/3)*(∫t in Ioi (0:ℝ),laplaceDiff t*sin (d*t)):=by
  have A:=damped_sin (a:=1) (by norm_num) d
  have B:=damped_sin (a:=2) (by norm_num) d
  unfold pairKernel laplaceDiff
  have A1:IntegrableOn (fun t=>exp (-t)*sin (d*t)) (Ioi 0):=by
    simpa only [neg_one_mul] using A.1
  have A2:(∫ t in Ioi (0:ℝ),exp (-t)*sin (d*t))=d/(1^2+d^2):=by
    simpa only [neg_one_mul] using A.2
  simp_rw [sub_mul]
  rw [integral_sub A1 B.1,A2,B.2]
  field_simp [show d^2+1≠0 by positivity,show d^2+4≠0 by positivity,
    show 1^2+d^2≠0 by positivity,show 2^2+d^2≠0 by positivity]
  ring

#print axioms actual_pair_kernel
end AdS5CFT4.Perturbative.FluxTube
