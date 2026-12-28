import AdS5CFT4.Moduli.CoulombThermalHolonomyModes
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Actual one-oscillator holonomy twisted trace for one complete
massive N=4 Gaussian multiplet. For Boltzmann factor r=e^{-βE}<1,
a boson contributes reciprocal (1-z) and an ordinary thermal fermion
contributes (1+z), z=r e^{iθ}. The real part pairs conjugate color
roots. Periodic fermions instead contribute (1-z) in the graded
trace. The winding expansion is a genuine convergent Taylor series.
The physical trace prescription is explicit, not a full interacting
thermal ensemble. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion.Holonomy
open Complex Real Finset
open scoped BigOperators

def fugacity(r θ:ℝ):ℂ:=(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)
def thermalGain(r θ:ℝ):ℝ:=Real.log ‖1+fugacity r θ‖-Real.log ‖1-fugacity r θ‖
def periodicGain(r θ:ℝ):ℝ:=Real.log ‖1-fugacity r θ‖-Real.log ‖1-fugacity r θ‖

theorem periodic_exact(r θ:ℝ):periodicGain r θ=0:=by simp [periodicGain]

theorem fugacity_norm(r θ:ℝ)(hr:0≤r):‖fugacity r θ‖=r:=by
  simp [fugacity,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,abs_of_nonneg hr]

theorem fugacity_power(r θ:ℝ)(n:ℕ):
    (fugacity r θ)^n=(r^n:ℝ)*Complex.exp ((((n:ℝ)*θ:ℝ):ℂ)*Complex.I):=by
  unfold fugacity
  rw [mul_pow,←Complex.exp_natCast_mul]
  push_cast
  ring_nf

theorem fugacity_power_real(r θ:ℝ)(n:ℕ):
    ((fugacity r θ)^n).re=r^n*Real.cos ((n:ℝ)*θ):=by
  rw [fugacity_power]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]

def winding(r θ:ℝ)(n:ℕ):ℝ:=(1-(-1:ℝ)^n)*r^n*Real.cos ((n:ℝ)*θ)/(n:ℝ)

theorem winding_hasSum(r θ:ℝ)(hr:0≤r)(h:r<1):
    HasSum (winding r θ) (thermalGain r θ):=by
  let z:=fugacity r θ
  have H:‖z‖<1:=by rw [fugacity_norm r θ hr];exact h
  have N:‖-z‖<1:=by simpa using H
  have S:∀n:ℕ,(z^n/(n:ℂ)-(-z)^n/(n:ℂ)).re=winding r θ n:=by
    intro n
    rw [show (-z)^n=(-1:ℂ)^n*z^n by rw [←mul_pow];simp]
    have T:((-1:ℂ)^n)=(((-1:ℝ)^n:ℝ):ℂ):=by push_cast;rfl
    rw [T,Complex.sub_re,Complex.div_natCast_re,Complex.div_natCast_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    -- restore the unexpanded real coefficient of the actual power
    change (fugacity r θ ^ n).re / (n:ℝ) -
      (-1:ℝ)^n*(fugacity r θ ^ n).re / (n:ℝ)=_
    rw [fugacity_power_real]
    unfold winding
    ring
  have R:=Complex.hasSum_re ((Complex.hasSum_taylorSeries_neg_log H).sub
      (Complex.hasSum_taylorSeries_neg_log N))
  simp only [S,Complex.sub_re,Complex.neg_re,Complex.log_re,sub_neg_eq_add] at R
  simpa [thermalGain,z,add_comm,sub_eq_add_neg,Complex.log_re] using R

theorem winding_even(r θ:ℝ)(k:ℕ):winding r θ (2*k)=0:=by
  unfold winding
  rw [pow_mul]
  norm_num

theorem winding_odd(r θ:ℝ)(k:ℕ):
    winding r θ (2*k+1)=2*r^(2*k+1)*Real.cos (((2*k+1:ℕ):ℝ)*θ)/((2*k+1:ℕ):ℝ):=by
  unfold winding
  rw [pow_add (-1:ℝ),pow_mul (-1:ℝ)]
  norm_num

theorem coeff_nonnegative(n:ℕ):0≤1-(-1:ℝ)^n:=by
  have H:|(-1:ℝ)^n|=1:=by simp [abs_pow]
  linarith [le_abs_self ((-1:ℝ)^n)]

theorem winding_maximum(r θ:ℝ)(hr:0≤r)(n:ℕ):
    winding r θ n≤winding r 0 n:=by
  have F:0≤(1-(-1:ℝ)^n)*r^n:=mul_nonneg (coeff_nonnegative n) (pow_nonneg hr _)
  unfold winding
  simp only [mul_zero,Real.cos_zero,mul_one]
  exact div_le_div_of_nonneg_right
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one ((n:ℝ)*θ)) F) (Nat.cast_nonneg n)

theorem actual_thermal_holonomy_max(r θ:ℝ)(hr:0≤r)(h:r<1):
    thermalGain r θ≤thermalGain r 0:=by
  rw [←(winding_hasSum r θ hr h).tsum_eq,←(winding_hasSum r 0 hr h).tsum_eq]
  exact (winding_hasSum r θ hr h).summable.tsum_le_tsum
    (winding_maximum r θ hr) (winding_hasSum r 0 hr h).summable

theorem actual_thermal_holonomy_strict(r θ:ℝ)(hr:0<r)(h:r<1)(hc:Real.cos θ<1):
    thermalGain r θ<thermalGain r 0:=by
  rw [←(winding_hasSum r θ hr.le h).tsum_eq,←(winding_hasSum r 0 hr.le h).tsum_eq]
  apply Summable.tsum_lt_tsum (i:=1) (winding_maximum r θ hr.le) _
      (winding_hasSum r θ hr.le h).summable (winding_hasSum r 0 hr.le h).summable
  simp [winding]
  nlinarith [mul_pos hr (sub_pos.mpr hc)]

#print axioms winding_hasSum
#print axioms winding_even
#print axioms winding_odd
#print axioms actual_thermal_holonomy_strict
end AdS5CFT4.Moduli.CoulombFermion.Holonomy
