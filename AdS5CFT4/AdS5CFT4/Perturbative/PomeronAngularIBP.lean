import AdS5CFT4.Localization.LatitudeBesselAngular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Fixed-twist Bessel slope: measured angular identities
The common factor π cancels from the conventional integer modified-Bessel
angular representation. Integration of the derivatives of
exp(x cos θ)sin θ, exp(x cos θ)sin(2θ) and
exp(x cos θ)sin θ(1−cos θ) supplies exact moments, including the small
weighted error needed for a genuine fixed-twist asymptotic. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Perturbative.Pomeron
open AdS5CFT4.Localization.LatitudeBesselAngular

def J (x:ℝ) (f:ℝ→ℝ):ℝ:=∫t in (0:ℝ)..π,weight x t*f t
def c (t:ℝ):ℝ:=cos t
def s (t:ℝ):ℝ:=sin t
def M (x:ℝ) (k:ℕ):ℝ:=J x (fun t=>(1-c t)^k)

theorem J_cont (x:ℝ) {f:ℝ→ℝ} (F:Continuous f):
    IntervalIntegrable (fun t=>weight x t*f t) volume 0 π :=
  ((weight_cont x).mul F).intervalIntegrable _ _
theorem J_add (x:ℝ) {f g:ℝ→ℝ} (F:Continuous f) (G:Continuous g):
    J x (fun t=>f t+g t)=J x f+J x g:=by
  unfold J
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (J_cont x F) (J_cont x G)
theorem J_sub (x:ℝ) {f g:ℝ→ℝ} (F:Continuous f) (G:Continuous g):
    J x (fun t=>f t-g t)=J x f-J x g:=by
  unfold J
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (J_cont x F) (J_cont x G)
theorem J_mul (x a:ℝ) (f:ℝ→ℝ):
    J x (fun t=>a*f t)=a*J x f:=by
  unfold J
  simp_rw [show ∀t,weight x t*(a*f t)=a*(weight x t*f t) by intro;ring]
  rw [intervalIntegral.integral_const_mul]
theorem J_one (x:ℝ):J x (fun _=>1)=I 0 x:=by simp [J,I]
theorem J_cos (n:ℕ) (x:ℝ):J x (fun t=>cos ((n:ℝ)*t))=I n x:=rfl
theorem J_c (x:ℝ):J x c=I 1 x:=by simp [J,c,I]
theorem M_one (x:ℝ):M x 1=I 0 x-I 1 x:=by
  unfold M
  simp only [pow_one]
  rw [J_sub x (f:=fun _=>1) (g:=c) continuous_const continuous_cos,J_one,J_c]

theorem weight_deriv (x t:ℝ):HasDerivAt (weight x) (-x*s t*weight x t) t:=by
  unfold weight s
  convert ((Real.hasDerivAt_cos t).const_mul x).exp using 1 <;>ring
theorem IBP (x:ℝ) {f f':ℝ→ℝ} (F:Continuous f) (F':Continuous f')
    (D:∀t,HasDerivAt f (f' t) t) (A:f 0=0) (B:f π=0):
    J x f'=x*J x (fun t=>s t*f t):=by
  have H(t:ℝ):HasDerivAt (fun u=>weight x u*f u)
      (weight x t*f' t-x*(weight x t*(s t*f t))) t:=by
    convert (weight_deriv x t).mul (D t) using 1 <;> ring
  have S:Continuous (fun t=>weight x t*(s t*f t)):= (weight_cont x).mul
    (continuous_sin.mul F)
  have W:IntervalIntegrable
    (fun t=>weight x t*f' t-x*(weight x t*(s t*f t))) volume 0 π:=
    (J_cont x F').sub (S.intervalIntegrable _ _ |>.const_mul _)
  have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>H t) W
  rw [A,B,mul_zero,mul_zero,sub_zero,
    intervalIntegral.integral_sub (J_cont x F') (S.intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul] at K
  unfold J
  linarith

theorem sin_moment(x:ℝ):x*J x (fun t=>s t^2)=I 1 x:=by
  have H:=IBP x continuous_sin continuous_cos Real.hasDerivAt_sin Real.sin_zero Real.sin_pi
  change J x c=x*J x (fun t=>s t*s t) at H
  simpa only [J_c,pow_two] using H.symm

theorem first_difference (x:ℝ):x*(I 0 x-I 2 x)=2*I 1 x:=by
  have E:(fun t:ℝ=>s t^2)=(fun t=>(2:ℝ)⁻¹*(1-cos (((2:ℕ):ℝ)*t))):=by
    funext t;unfold s;norm_num only [Nat.cast_ofNat];rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have H:=sin_moment x
  rw [E,J_mul,J_sub x (f:=fun _=>1) (g:=fun t=>cos (((2:ℕ):ℝ)*t))
    continuous_const (continuous_cos.comp (continuous_const.mul continuous_id)),J_one,J_cos] at H
  norm_num at H
  linarith

theorem recurrence_13 (x:ℝ):x*(I 1 x-I 3 x)=4*I 2 x:=by
  have D(t:ℝ):HasDerivAt (fun u=>sin (2*u)) (2*cos (2*t)) t:=by
    have K:HasDerivAt (fun u:ℝ=>2*u) 2 t:=by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    convert (Real.hasDerivAt_sin (2*t)).comp t K using 1
    · rfl
    · ring
  have H:=IBP x (f:=fun t=>sin (2*t)) (f':=fun t=>2*cos (2*t))
    (continuous_sin.comp (continuous_const.mul continuous_id))
    (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))) D
    (by simp) (by simpa using Real.sin_two_pi)
  have E:(fun t:ℝ=>s t*sin (2*t))=(fun t=>(2:ℝ)⁻¹*(c t-cos (((3:ℕ):ℝ)*t))):=by
    funext t
    have H1:=Real.cos_sub (2*t) t
    have H2:=Real.cos_add (2*t) t
    rw [show 2*t-t=t by ring] at H1
    rw [show 2*t+t=3*t by ring] at H2
    unfold s c;norm_num only [Nat.cast_ofNat];linarith
  rw [E,J_mul,J_mul,
    show (fun t:ℝ=>cos (2*t))=(fun t=>cos (((2:ℕ):ℝ)*t)) by rfl,J_cos,
    J_sub x (f:=c) (g:=fun t=>cos (((3:ℕ):ℝ)*t))
    continuous_cos (continuous_cos.comp (continuous_const.mul continuous_id)),J_c,J_cos] at H
  norm_num at H
  linarith

theorem weighted_error (x:ℝ):
    x*J x (fun t=>s t^2*(1-c t))=I 1 x-I 2 x:=by
  have F:Continuous (fun t:ℝ=>s t*(1-c t)):=continuous_sin.mul (continuous_const.sub continuous_cos)
  have D(t:ℝ):HasDerivAt (fun u=>s u*(1-c u)) (c t-cos (2*t)) t:=by
    have H:=(Real.hasDerivAt_sin t).mul ((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t))
    convert H using 1
    · rfl
    · change cos t-cos (2*t)=cos t*(1-cos t)+sin t*(0- -sin t)
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have H:=IBP x (f:=fun t=>s t*(1-c t)) (f':=fun t=>c t-cos (2*t)) F (continuous_cos.sub (continuous_cos.comp (continuous_const.mul continuous_id)))
    D (by simp [s]) (by simp [s])
  rw [show (fun t:ℝ=>c t-cos (2*t))=(fun t=>c t-cos (((2:ℕ):ℝ)*t)) by norm_num,
    J_sub x (f:=c) (g:=fun t=>cos (((2:ℕ):ℝ)*t)) continuous_cos (continuous_cos.comp (continuous_const.mul continuous_id)),J_c,J_cos,
    show (fun t:ℝ=>s t*(s t*(1-c t)))=(fun t=>s t^2*(1-c t)) by funext;ring] at H
  exact H.symm

end AdS5CFT4.Perturbative.Pomeron
#print axioms AdS5CFT4.Perturbative.Pomeron.weighted_error
