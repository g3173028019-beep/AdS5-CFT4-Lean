import AdS5CFT4.Perturbative.QSCNLOLaurentMeasure
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries

/-! Genuine twice-smooth periodic functions have absolutely
summable measured complex Fourier coefficients. Twice applying
the actual finite-interval integration by parts gives the
1/k² majorant. This is used for the physical QSC source rather
than assuming its Laurent coefficients summable. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real MeasureTheory Set
open AdS5CFT4.Perturbative.QSC.Curvature (mode mode_norm avg circleMeasure)
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def fourierRead(f:ℝ→ℂ)(k:ℤ):ℂ:=avg (fun θ=>f θ*mode (-k) θ)

theorem mode_hasDerivAt(k:ℤ)(θ:ℝ):
    HasDerivAt (mode k) ((k:ℂ)*I*mode k θ) θ:=by
  let a:ℂ:=(k:ℂ)*I
  have H:HasDerivAt (fun z:ℂ=>Complex.exp (a*z)) (a*Complex.exp (a*(θ:ℂ))) (θ:ℂ):=by
    convert (Complex.hasDerivAt_exp (a*(θ:ℂ))).comp (θ:ℂ)
      ((hasDerivAt_id (θ:ℂ)).const_mul a) using 1 <;> first | rfl | ring
  have E:(fun y:ℝ=>Complex.exp (a*(y:ℂ)))=mode k:=by
    funext t;unfold mode a;congr 1;ring
  have K:=H.comp_ofReal
  rw [E] at K
  change HasDerivAt (mode k) (a*mode k θ) θ
  convert K using 1
  unfold mode a
  congr 2
  ring

theorem mode_at_zero(k:ℤ):mode k 0=1:=by simp [mode]
theorem mode_at_period(k:ℤ):mode k (2*π)=1:=by
  unfold mode
  rw [show (k:ℂ)*(↑(2*π:ℝ):ℂ)*I=(k:ℂ)*(2*(π:ℂ)*I) by push_cast;ring,
    exp_int_mul_two_pi_mul_I]

theorem mode_continuous(k:ℤ):Continuous (mode k):=by unfold mode;fun_prop

theorem fourier_interval(f:ℝ→ℂ)(k:ℤ):
    fourierRead f k=1/(2*(π:ℂ))*(∫θ in (0:ℝ)..2*π,f θ*mode (-k) θ):=by
  unfold fourierRead avg circleMeasure
  rw [intervalIntegral.integral_of_le (by positivity:0≤2*π)]

theorem fourier_deriv(f:ℝ→ℂ)(D:ContDiff ℝ 1 f)(P:Function.Periodic f (2*π))(k:ℤ):
    fourierRead (deriv f) k=(k:ℂ)*I*fourierRead f k:=by
  have A:∀t:ℝ,HasDerivAt (fun θ=>f θ*mode (-k) θ)
      (deriv f t*mode (-k) t-((k:ℂ)*I)*(f t*mode (-k) t)) t:=by
    intro t
    have H:=((D.differentiable (by decide) t).hasDerivAt).mul (mode_hasDerivAt (-k) t)
    apply H.congr_deriv
    push_cast
    ring
  have B:Continuous (fun t=>deriv f t*mode (-k) t):=D.continuous_deriv_one.mul (mode_continuous _)
  have C:Continuous (fun t=>((k:ℂ)*I)*(f t*mode (-k) t)):=
    continuous_const.mul (D.continuous.mul (mode_continuous _))
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*π)
    (fun t _=>A t) ((B.sub C).intervalIntegrable _ _)
  have Q:f (2*π)=f 0:=by simpa using P 0
  rw [mode_at_period,mode_at_zero,Q,mul_one,sub_self,
    intervalIntegral.integral_sub (B.intervalIntegrable _ _) (C.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at H
  rw [fourier_interval,fourier_interval]
  linear_combination (1/(2*(π:ℂ)))*H

theorem deriv_is_periodic(f:ℝ→ℂ)(P:Function.Periodic f (2*π)):
    Function.Periodic (deriv f) (2*π):=by
  intro θ
  have H:(fun t:ℝ=>f (t+2*π))=f:=funext P
  have E:=deriv_comp_add_const f (2*π) θ
  rw [H] at E
  exact E.symm

theorem fourier_second_deriv(f:ℝ→ℂ)(D:ContDiff ℝ 2 f)(P:Function.Periodic f (2*π))(k:ℤ):
    fourierRead (deriv (deriv f)) k= -(k:ℂ)^2*fourierRead f k:=by
  have D':ContDiff ℝ 1 (deriv f):=D.deriv'
  rw [fourier_deriv _ D' (deriv_is_periodic f P),fourier_deriv f (D.of_le (by decide)) P]
  ring_nf
  simp [I_sq]

theorem fourier_uniform_bound(f:ℝ→ℂ)(F:Continuous f):
    ∃M:ℝ,0≤M ∧ ∀k:ℤ,‖fourierRead f k‖≤M:=by
  obtain ⟨M,B⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=2*π)).exists_bound_of_continuousOn F.continuousOn
  have T:0≤2*π:=by positivity
  have M0:0≤M:=(norm_nonneg _).trans (B 0 ⟨le_rfl,T⟩)
  refine ⟨M,M0,?_⟩
  intro k
  rw [fourier_interval,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
    (f:=fun θ=>f θ*mode (-k) θ) (C:=M) (fun θ θM=>by
      rw [norm_mul,mode_norm,mul_one]
      rw [uIoc_of_le T] at θM
      exact B θ ⟨θM.1.le, θM.2⟩)
  rw [sub_zero,abs_of_nonneg T] at H
  calc
    _≤1/(2*π)*(M*(2*π)):=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by field_simp [Real.pi_ne_zero]

theorem smooth_fourier_abs(f:ℝ→ℂ)(D:ContDiff ℝ 2 f)(P:Function.Periodic f (2*π)):
    Summable (fun k:ℤ=>‖fourierRead f k‖):=by
  have D':ContDiff ℝ 1 (deriv f):=D.deriv'
  obtain ⟨M,M0,B⟩:=fourier_uniform_bound (deriv (deriv f)) D'.continuous_deriv_one
  have S:Summable (fun k:ℤ=>M/(k:ℝ)^2):=by
    simpa only [mul_one_div] using (Real.summable_one_div_int_pow.mpr (by decide:1<2)).mul_left M
  have Z:Summable (fun k:ℤ=>if k=0 then ‖fourierRead f 0‖ else 0):=(hasSum_ite_eq _ _).summable
  apply (S.add Z).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro k
  by_cases K:k=0
  · subst k;simp
  · have E:=congrArg norm (fourier_second_deriv f D P k)
    rw [norm_mul,norm_neg,norm_pow,Complex.norm_intCast,sq_abs] at E
    have A:0<(k:ℝ)^2:=sq_pos_of_ne_zero (by exact_mod_cast K)
    simp only [K,ite_false,add_zero]
    apply (le_div_iff₀ A).2
    rw [mul_comm,←E]
    exact B k

#print axioms fourier_deriv
#print axioms smooth_fourier_abs
end AdS5CFT4.Perturbative.QSC.NLOLaurent
