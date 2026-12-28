import AdS5CFT4.Gauge.CenterWallThermalMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Gaussian determinant logarithms: actual conjugate phases. The
one-loop Gaussian functional determinant reduces to these thermal
oscillators (input); the absolute, convergent winding expansion is
independently checked. -/
namespace AdS5CFT4.Gauge.CenterWall
open Real Set MeasureTheory
noncomputable section

def phase (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)

def gaussianLog (x θ:ℝ) : ℝ := log ‖1-(x:ℂ)*phase θ‖

theorem phase_norm (θ : ℝ) : ‖phase θ‖=1 := by
  exact Complex.norm_exp_ofReal_mul_I θ

theorem oscillator {x : ℝ} (hx : |x|<1) (θ:ℝ) :
    HasSum (fun n:ℕ=>x^n*cos (n*θ)/n) (-gaussianLog x θ) := by
  have h : ‖(x:ℂ)*phase θ‖<1 := by
    rwa [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have A:=Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)
  simp only [Complex.neg_re,Complex.log_re] at A
  convert A using 1
  · ext n
    unfold phase
    rw [mul_pow,←Complex.exp_natCast_mul]
    rw [←Complex.ofReal_natCast n,←Complex.ofReal_pow,Complex.div_ofReal_re]
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re]
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rfl

def relativeLog (x q:ℝ) : ℝ :=
  gaussianLog x (2*π*q)-gaussianLog x 0 -
  gaussianLog (-x) (2*π*q)+gaussianLog (-x) 0

theorem actual_log_sum {x : ℝ} (hx:|x|<1) (q:ℝ) :
    HasSum (fun n:ℕ=>coefficient q n*x^n) (relativeLog x q) := by
  have hneg:|(-x)|<1:=by simpa using hx
  have a:=oscillator hx 0
  have b:=oscillator hx (2*π*q)
  have c:=oscillator hneg (2*π*q)
  have d:=oscillator hneg 0
  convert ((a.sub b).add c).sub d using 1
  · ext n
    unfold coefficient
    simp only [mul_zero,cos_zero,mul_one]
    rw [show -x=(-1)*x by ring,mul_pow]
    rw [show (n:ℝ)*(2*π*q)=2*π*n*q by ring]
    ring
  · unfold relativeLog
    ring

theorem actual_momentum_log {T p:ℝ} (hT:0<T) (hp:0<p) (q:ℝ) :
    (∑' n:ℕ,momentum T q n p)= p^2*relativeLog (exp (-(p/T))) q := by
  let x:=exp (-(p/T))
  have hx:|x|<1:=by rw [abs_of_pos (exp_pos _)];exact exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hp hT))
  have a:=(actual_log_sum hx q).mul_left (p^2)
  apply HasSum.tsum_eq
  convert a using 1
  ext n
  unfold momentum expMode x
  rw [←Real.exp_natCast_mul]
  ring_nf

theorem true_log_integral {T q : ℝ} (hT : 0<T) (hq:q∈Icc (0:ℝ) 1) :
    (∫ p in Ioi (0:ℝ),p^2*relativeLog (exp (-(p/T))) q)
      =2*T^3*(π^4/3*profile q) := by
  rw [←all_modes hT hq]
  exact setIntegral_congr_fun measurableSet_Ioi (fun p hp=>(actual_momentum_log hT hp q).symm)

#print axioms oscillator
#print axioms true_log_integral
end
end AdS5CFT4.Gauge.CenterWall
