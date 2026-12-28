import AdS5CFT4.SUSY.DolanOsborn
/-! Actual analytic ODE and normalized OPE seed for the
generic neutral long OSp(4*|4) D1 block.
Physical source is the reduced function in arXiv:1806.01862
Eq.2.15, independently arXiv:2103.10440 A7; its quadratic
Casimir eigenvalue Δ(Δ+3) is compared to Eq.5 of that paper.
We derive the reduced differential operator from this actual
hypergeometric function; do not claim a first-principles
construction of the full super-Casimir on unconstrained
superspace or the physical OPE spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.DefectLine
open Blocks Filter
open scoped Topology ENNReal

def lp(Δ:ℂ):ScalarSeries:=gauss (Δ+1) ((Δ+1)+1) (2*((Δ+1)+1))
def reducedLong(Δ x:ℂ):ℂ:=(1/(1-Δ))*(x^(Δ+1)*(lp Δ).sum x)
def reducedODE(f:ℂ→ℂ)(x:ℂ):ℂ:=
 x^2*(1-x)*deriv (deriv f) x+2*x*(1-x)*deriv f x-2*f x
theorem regular_long{Δ:ℝ}(h:1<Δ):Regular (2*((((Δ:ℂ)+1)+1))) :=by
 intro n E
 have H:=congrArg Complex.re E
 simp [Complex.mul_re] at H
 linarith [show 0≤(n:ℝ) by positivity]

/-- Scalar conjugation calculation, separated from the
analytic series and power functions to keep elaboration bounded. -/
lemma long_scalar_conjugation(Δ x C Z A B D:ℂ)(hx:x≠0)
 (E:x*(1-x)*D+(2*((Δ+1)+1)-((Δ+1)+((Δ+1)+1)+1)*x)*B-(Δ+1)*((Δ+1)+1)*A=0):
 x^2*(1-x)*(C*(((Δ+1)*Δ*Z/x^2)*A+2*((Δ+1)*Z/x)*B+Z*D))+
  2*x*(1-x)*(C*(((Δ+1)*Z/x)*A+Z*B))-2*(C*(Z*A))=Δ*(Δ+3)*(C*(Z*A)):=by
 linear_combination (norm := (field_simp [hx] <;>ring)) (C*Z*x)*E

theorem actual_long_normalization(Δ:ℂ)(reg:Regular (2*((Δ+1)+1))):
 Tendsto (fun x:ℂ=>reducedLong Δ x/x^(Δ+1)) (𝓝[≠]0) (𝓝 (1/(1-Δ))):=by
 let p:=lp Δ
 have P:‖(0:ℂ)‖ₑ<p.radius:=by
  change ‖(0:ℂ)‖ₑ<(gauss (Δ+1) ((Δ+1)+1) (2*((Δ+1)+1))).radius
  simpa only [enorm_zero] using zero_lt_one.trans_le (gauss_radius _ _ _ reg)
 have H: Tendsto p.sum (𝓝[≠]0) (𝓝 (p.sum 0)):=(slope_deriv p P).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have Q:p.sum 0=1:=gauss_normalization _ _ _
 rw [Q] at H
 have T:=H.const_mul (1/(1-Δ))
 rw [mul_one] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with x hx
 have nz:x≠0:=hx
 have n:x^(Δ+1)≠0:=Complex.cpow_ne_zero_iff.mpr (Or.inl nz)
 change (1/(1-Δ))*p.sum x=(1/(1-Δ))*(x^(Δ+1)*p.sum x)/x^(Δ+1)
 rw [mul_div_assoc,mul_div_cancel_left₀ _ n]

#print axioms long_scalar_conjugation
#print axioms actual_long_normalization
end AdS5CFT4.SUSY.DefectLine
