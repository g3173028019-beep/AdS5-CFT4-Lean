import AdS5CFT4.Localization.MassKernel
import AdS5CFT4.Localization.DefectScalarAbel
/-! Independent integral of the actual Barnes curvature mode:
2*n∫₀∞ t e^(−nt)(1−cos(xt))dt. The identity follows from the
previously verified complex Laplace transform on the true half-line,
not from expanding in x. Every integrand is nonnegative for t>0. -/
noncomputable section
open Real MeasureTheory Set Complex
namespace AdS5CFT4.Localization.LargeChargeRadial
open MassKernel DefectScalarAbel
def lapArgument(n x:ℝ):ℂ:=-(n:ℂ)+(x:ℂ)*Complex.I
def lapCos(n x t:ℝ):ℝ:=t*Real.exp (-n*t)*Real.cos (x*t)
lemma lap_re(n x t:ℝ):(lap1 (lapArgument n x) t).re=lapCos n x t:=by
  unfold lap1 lapArgument lapCos
  simp [Complex.mul_re,Complex.mul_im,Complex.exp_re]
  ring
lemma lapCos_int{n:ℝ}(N:0<n)(x:ℝ):IntegrableOn (lapCos n x) (Ioi (0:ℝ)):=by
  have H: (lapArgument n x).re<0:=by simpa [lapArgument] using neg_lt_zero.mpr N
  have J:IntegrableOn (fun t:ℝ↦(lap1 (lapArgument n x) t).re) (Ioi (0:ℝ)):=(lap_L1 H).re
  simpa only [lap_re] using J
lemma lapCos_value{n:ℝ}(N:0<n)(x:ℝ):
    (∫t in Ioi (0:ℝ),lapCos n x t)=(n^2-x^2)/(n^2+x^2)^2:=by
  have H: (lapArgument n x).re<0:=by simpa [lapArgument] using neg_lt_zero.mpr N
  have J:=integral_re (lap_L1 H)
  rw [show (∫a in Ioi (0:ℝ),lap1 (lapArgument n x) a)=laplace (lapArgument n x) from rfl,
      exact_laplace H] at J
  change (∫t in Ioi (0:ℝ),(lap1 (lapArgument n x) t).re)=(1/(lapArgument n x)^2).re at J
  have E:(fun t:ℝ↦(lap1 (lapArgument n x) t).re)=lapCos n x:=funext (lap_re n x)
  rw [E] at J
  rw [J]
  unfold lapArgument
  simp [Complex.div_re,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  field_simp [show n*n+x*x≠0 by nlinarith [sq_pos_of_pos N,sq_nonneg x]]
  <;> ring
def modeWeight(n t:ℝ):ℝ:=2*n*t*Real.exp (-n*t)
def modeIntegrand(n x t:ℝ):ℝ:=modeWeight n t*(1-Real.cos (x*t))
lemma weight_nonneg{n t:ℝ}(N:0<n)(T:0<t):0 ≤ modeWeight n t:=by unfold modeWeight;positivity
lemma mode_nonneg{n t:ℝ}(N:0<n)(T:0<t)(x:ℝ):0 ≤ modeIntegrand n x t:=
  mul_nonneg (weight_nonneg N T) (sub_nonneg.2 (Real.cos_le_one _))
lemma mode_point(n x t:ℝ):modeIntegrand n x t=2*n*(lapCos n 0 t-lapCos n x t):=by
  simp [modeIntegrand,modeWeight,lapCos];ring
lemma mode_integrable{n:ℝ}(N:0<n)(x:ℝ):IntegrableOn (modeIntegrand n x) (Ioi (0:ℝ)):=by
  rw [show modeIntegrand n x=(fun t:ℝ↦2*n*(lapCos n 0 t-lapCos n x t)) from funext (mode_point n x)]
  exact ((lapCos_int N 0).sub (lapCos_int N x)).const_mul _
theorem curvature_fourier(j:ℕ)(x:ℝ):
    curvature j x=(∫t in Ioi (0:ℝ),modeIntegrand (p j) x t):=by
  have P:=p_pos j
  simp_rw [mode_point]
  rw [integral_const_mul,integral_sub (lapCos_int P 0) (lapCos_int P x),lapCos_value P,lapCos_value P]
  unfold curvature
  field_simp [P.ne',show (p j)^2+x^2≠0 by positivity]
  ring
#print axioms curvature_fourier
end AdS5CFT4.Localization.LargeChargeRadial
