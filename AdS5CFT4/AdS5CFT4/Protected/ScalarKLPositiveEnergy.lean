import AdS5CFT4.Protected.ScalarKLDensity
import AdS5CFT4.Moduli.LightlikeSubordination

/-! True positive-energy shell Laplace representation of the
partially Fourier-transformed massive flat Euclidean Green.
We reuse only the genuinely measured mathematical Gaussian
subordination identity kernel_halves from the independent
Lightlike branch, not its Wilson or thermal interpretation.
ω=√(|p|²+μ)>0, τ>0. The time proper-time integral equals
exp(−ωτ)/(2ω) with exact normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real AdS5CFT4.Moduli.Lightlike.Broadening
def timeHeat(ω τ t:ℝ):ℝ:=
  Real.exp (-(ω^2)*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t)
def timeMap(ω x:ℝ):ℝ:=(x/ω)^2
lemma timeMap_image(ω:ℝ)(hω:0<ω):timeMap ω '' Ioi 0=Ioi 0:=by
  ext t;constructor
  · rintro ⟨x,hx,rfl⟩;change 0<(x/ω)^2;exact sq_pos_of_pos (div_pos hx hω)
  · intro h;have ht:0<t:=h
    refine ⟨ω*Real.sqrt t,mul_pos hω (sqrt_pos.mpr ht),?_⟩
    unfold timeMap
    rw [mul_div_cancel_left₀ _ hω.ne',sq_sqrt ht.le]
lemma timeMap_inj(ω:ℝ)(hω:0<ω):InjOn (timeMap ω) (Ioi 0):=by
  intro x hx y hy eq
  have A:0<x/ω:=div_pos hx hω
  have B:0<y/ω:=div_pos hy hω
  have H:x/ω=y/ω:=by unfold timeMap at eq;nlinarith [sq_nonneg (x/ω-y/ω)]
  exact (div_left_inj' hω.ne').mp H
lemma timeMap_jet(ω x:ℝ)(hω:0<ω):
    HasDerivAt (timeMap ω) (2*x/ω^2) x:=by
  have H:=((hasDerivAt_id x).div_const ω).pow 2
  convert H using 1
  · funext y;rfl
  · norm_num;field_simp [hω.ne'] <;>ring
theorem true_time_subordination(ω τ:ℝ)(hω:0<ω)(hτ:0<τ):
    (∫t:ℝ in Ioi 0,timeHeat ω τ t)=Real.exp (-ω*τ)/(2*ω):=by
  have E:=integral_image_eq_integral_abs_deriv_smul (s:=Ioi (0:ℝ)) (f:=timeMap ω)
    measurableSet_Ioi (fun x _=>(timeMap_jet ω x hω).hasDerivWithinAt) (timeMap_inj ω hω) (timeHeat ω τ)
  rw [timeMap_image ω hω] at E
  rw [E]
  have qPos:0<ω*τ/2:=by positivity
  have H(x:ℝ)(hx:0<x):
      |2*x/ω^2| • timeHeat ω τ (timeMap ω x)=
      (Real.exp (-ω*τ)/(ω*Real.sqrt π))*kernel (ω*τ/2) x:=by
    unfold timeHeat timeMap kernel transform
    rw [smul_eq_mul,abs_of_pos (by positivity),Real.sqrt_sq (div_nonneg hx.le hω.le)]
    have J:-(ω^2)*(x/ω)^2-τ^2/(4*(x/ω)^2)=-ω*τ-(x-(ω*τ/2)/x)^2:=by field_simp [hω.ne',hx.ne'];ring
    rw [J,sub_eq_add_neg,Real.exp_add]
    field_simp [hω.ne',hx.ne',(sqrt_pos.mpr Real.pi_pos).ne'] <;>ring
  rw [show (∫x:ℝ in Ioi 0,|2*x/ω^2| • timeHeat ω τ (timeMap ω x))=
      ∫x:ℝ in Ioi 0,(Real.exp (-ω*τ)/(ω*Real.sqrt π))*kernel (ω*τ/2) x by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx;exact H x hx]
  rw [integral_const_mul,(kernel_halves qPos).2.2]
  field_simp [hω.ne',(sqrt_pos.mpr Real.pi_pos).ne']
/-- Positive-energy free oscillator factor with the independently
given relativistic mass shell; its exact heat representation is
not assumed as a contour identity. -/
def shell(τ p μ:ℝ):ℝ:=Real.exp (-Real.sqrt (p^2+μ)*τ)/(2*Real.sqrt (p^2+μ))
theorem actual_shell_heat(τ p μ:ℝ)(hτ:0<τ)(hμ:0<μ):
    (∫t:ℝ in Ioi 0,Real.exp (-(p^2+μ)*t-τ^2/(4*t))/(2*Real.sqrt π*Real.sqrt t))=shell τ p μ:=by
  have q:0<p^2+μ:=by positivity
  have I:=true_time_subordination (Real.sqrt (p^2+μ)) τ (Real.sqrt_pos.mpr q) hτ
  unfold timeHeat at I
  rw [Real.sq_sqrt q.le] at I
  exact I
#print axioms true_time_subordination
#print axioms actual_shell_heat
end AdS5CFT4.Protected.ScalarKL
