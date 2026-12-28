import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual 6-point MRK logarithmic weight on a circle strictly
inside the unit disk. Its convergent Taylor modes come from the
principal complex logarithm (not a formal Fourier ansatz). -/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointRegge
open Complex MeasureTheory
open scoped Topology

def point(r θ:ℝ):ℂ:=(r:ℂ)*Complex.exp ((θ:ℂ)*I)
-- Parenthesize the argument: physical log |1+w|^2.
def diskLog(r θ:ℝ):ℝ:=Real.log (‖1+point r θ‖^2)
def coeff(r:ℝ)(n:ℕ):ℝ:=(-1)^n*r^(n+1)/(n+1)
def mode(r:ℝ)(n:ℕ)(θ:ℝ):ℝ:=coeff r n*Real.cos ((n+1:ℕ)*θ)

theorem point_norm(r θ:ℝ):‖point r θ‖=|r|:=by
  simp [point,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs]
theorem point_ne_pole {r:ℝ}(R:0≤r)(H:r<1)(θ:ℝ):1+point r θ≠0:=by
  have V:‖point r θ‖<1:=by rw [point_norm,abs_of_nonneg R];exact H
  exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one V)

theorem actual_log_fourier {r:ℝ}(R:0≤r)(H:r<1)(θ:ℝ):
    HasSum (fun n=>2*mode r n θ) (diskLog r θ):=by
  have V:‖point r θ‖<1:=by rw [point_norm,abs_of_nonneg R];exact H
  have A:=Complex.hasSum_taylorSeries_log V
  have B:HasSum (fun n:ℕ=> (-1:ℂ)^(n+1+1)*(point r θ)^(n+1)/(n+1:ℕ)) (Complex.log (1+point r θ)):=by
    simpa only [Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero] using
      (hasSum_nat_add_iff' 1).mpr A
  have C:HasSum (fun n:ℕ=>( (-1:ℂ)^(n+1+1)*(point r θ)^(n+1)/(n+1:ℕ)).re)
      (Real.log ‖1+point r θ‖):=by
    simpa only [Complex.reCLM_apply,Complex.log_re] using Complex.reCLM.hasSum B
  unfold diskLog
  rw [Real.log_pow]
  have D:=C.mul_left 2
  apply D.congr_fun
  intro n
  unfold mode coeff point
  rw [mul_pow,←Complex.exp_natCast_mul]
  rw [show (-1:ℂ)^(n+1+1)=(-1)^n by rw [pow_succ,pow_succ];ring]
  rw [show (-1:ℂ)^n*((r:ℂ)^(n+1)*Complex.exp ((n+1:ℕ)*((θ:ℂ)*I)))/(n+1:ℕ)=
      (((-1:ℝ)^n*r^(n+1)/(n+1:ℕ):ℝ):ℂ)*
        Complex.exp ((((n+1:ℕ)*θ:ℝ):ℂ)*I) by push_cast;ring]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
  simp

theorem coeff_bound {r:ℝ}(R:0≤r)(n:ℕ):|coeff r n|≤r^(n+1):=by
  unfold coeff
  rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (pow_nonneg R _),abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)]
  apply div_le_self (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem coeff_abs {r:ℝ}(R:0≤r)(H:r<1):Summable (fun n=>|coeff r n|):=by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (coeff_bound R)
  exact (summable_geometric_of_lt_one R H).mul_right r |>.congr (fun n=>by rw [pow_succ])
theorem mode_bound(r:ℝ)(n:ℕ)(θ:ℝ):|mode r n θ|≤|coeff r n|:=by
  unfold mode
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

#print axioms actual_log_fourier
#print axioms coeff_abs
end AdS5CFT4.Perturbative.AdjointRegge
