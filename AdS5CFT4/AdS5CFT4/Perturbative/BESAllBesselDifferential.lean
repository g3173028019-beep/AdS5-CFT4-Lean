import AdS5CFT4.Perturbative.BESAllBessel
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! Differential and order recurrences of the actual Poisson
integrals J_n(2x), at every nonnegative integer n. No
Bessel series or strong-coupling asymptotic table is assumed.
Parity signs are verified against the original real kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set Filter
open scoped Interval Topology

def phaseSign(n:ℕ):ℝ:=(-1:ℝ)^(n/2)
def jInt(n:ℕ)(x θ:ℝ):ℝ:=phaseSign n/π*cos ((n:ℝ)*θ)*evenWave n x θ
def jDiff(n:ℕ)(x θ:ℝ):ℝ:=phaseSign n/π*cos ((n:ℝ)*θ)*
  (if n%2=0 then -2*cos θ*sin (2*x*cos θ) else 2*cos θ*cos (2*x*cos θ))

theorem jInt_integral(n:ℕ)(x:ℝ):(∫θ in (0:ℝ)..π,jInt n x θ)=allJ n x:=by
  unfold jInt allJ phaseSign
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

theorem phaseSign_abs(n:ℕ):|phaseSign n|=1:=by simp [phaseSign]

theorem allJ_raw_bound(n:ℕ)(x:ℝ):|allJ n x|≤1:=by
  unfold allJ
  rw [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos pi_pos,←Real.norm_eq_abs]
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=1)
    (f:=fun θ=>cos ((n:ℝ)*θ)*evenWave n x θ) (fun θ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      unfold evenWave
      split
      · exact (mul_le_mul (abs_cos_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
      · exact (mul_le_mul (abs_cos_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num))
  calc _≤1/π*(1*|π-0|):=mul_le_mul_of_nonneg_left E (by positivity)
       _=1:=by rw [sub_zero,abs_of_pos pi_pos];field_simp

theorem jInt_cont(n:ℕ)(x:ℝ):Continuous (jInt n x):=by unfold jInt evenWave;split <;> fun_prop
theorem jDiff_cont(n:ℕ)(x:ℝ):Continuous (jDiff n x):=by unfold jDiff;split <;> fun_prop

theorem jDiff_bound(n:ℕ)(x θ:ℝ):‖jDiff n x θ‖≤2/π:=by
  unfold jDiff
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div,phaseSign_abs,abs_of_pos pi_pos]
  have H:|(if n%2=0 then -2*cos θ*sin (2*x*cos θ) else 2*cos θ*cos (2*x*cos θ))|≤2:=by
    split <;> simp only [abs_mul,abs_neg,abs_of_pos (by norm_num:(2:ℝ)>0)]
    · nlinarith only [abs_cos_le_one θ,abs_sin_le_one (2*x*cos θ),
        mul_le_mul (abs_cos_le_one θ) (abs_sin_le_one (2*x*cos θ)) (abs_nonneg _) zero_le_one]
    · nlinarith only [mul_le_mul (abs_cos_le_one θ) (abs_cos_le_one (2*x*cos θ)) (abs_nonneg _) zero_le_one]
  calc
    _≤1/π*1*2:=by gcongr;exact abs_cos_le_one _
    _=_:=by ring

theorem allJ_derivative(n:ℕ)(x:ℝ):
    HasDerivAt (allJ n) (∫θ in (0:ℝ)..π,jDiff n x θ) x:=by
  have E(u θ:ℝ):HasDerivAt (fun v=>jInt n v θ) (jDiff n u θ) u:=by
    unfold jInt jDiff evenWave
    have D:=((hasDerivAt_id' u).const_mul 2).mul_const (cos θ)
    by_cases P:n%2=0
    · simp only [P,if_true]
      convert D.cos.const_mul (phaseSign n/π*cos ((n:ℝ)*θ)) using 1 <;> ring
    · simp only [P,if_false]
      convert D.sin.const_mul (phaseSign n/π*cos ((n:ℝ)*θ)) using 1 <;> ring
  rw [show allJ n=(fun u=>∫θ in (0:ℝ)..π,jInt n u θ) by funext u;exact (jInt_integral n u).symm]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=π) (μ:=volume) (F:=fun u=>jInt n u) (F':=fun u=>jDiff n u)
    (bound:=fun _=>2/π) univ_mem (.of_forall fun u=>(jInt_cont n u).aestronglyMeasurable)
    ((jInt_cont n x).intervalIntegrable _ _) (jDiff_cont n x).aestronglyMeasurable
    (ae_of_all _ fun θ _ u _=>jDiff_bound n u θ) intervalIntegrable_const
    (ae_of_all _ fun θ _ u _=>E u θ)).2

theorem phaseSign_two(n:ℕ):phaseSign (n+2)= -phaseSign n:=by
  unfold phaseSign
  rw [show (n+2)/2=n/2+1 by omega,pow_succ]
  ring

theorem phaseSign_succ_even(n:ℕ)(P:n%2=0):phaseSign (n+1)=phaseSign n:=by
  unfold phaseSign
  rw [show (n+1)/2=n/2 by omega]

theorem phaseSign_succ_odd(n:ℕ)(P:n%2=1):phaseSign (n+1)= -phaseSign n:=by
  unfold phaseSign
  rw [show (n+1)/2=n/2+1 by omega,pow_succ]
  ring

theorem jDiff_adjacent(n:ℕ)(x θ:ℝ):jDiff (n+1) x θ=jInt n x θ-jInt (n+2) x θ:=by
  have E:cos ((n:ℝ)*θ)+cos (((n:ℝ)+2)*θ)=2*cos (((n:ℝ)+1)*θ)*cos θ:=by
    rw [show (n:ℝ)*θ=((n:ℝ)+1)*θ-θ by ring,show ((n:ℝ)+2)*θ=((n:ℝ)+1)*θ+θ by ring,
      cos_sub,cos_add]
    ring
  unfold jDiff jInt evenWave
  rw [phaseSign_two]
  push_cast
  by_cases P:n%2=0
  · rw [phaseSign_succ_even n P]
    simp only [P,show (n+1)%2=1 by omega,show (n+2)%2=0 by omega,if_true,if_false]
    norm_num
    linear_combination phaseSign n/π*cos (2*x*cos θ)*(-E)
  · rw [phaseSign_succ_odd n (by omega)]
    simp only [P,show (n+1)%2=0 by omega,show (n+2)%2=1 by omega,if_true,if_false]
    norm_num
    linear_combination phaseSign n/π*sin (2*x*cos θ)*(-E)

theorem allJ_der_adjacent(n:ℕ)(x:ℝ):
    HasDerivAt (allJ (n+1)) (allJ n x-allJ (n+2) x) x:=by
  have H:=allJ_derivative (n+1) x
  simp_rw [jDiff_adjacent] at H
  rw [intervalIntegral.integral_sub ((jInt_cont n x).intervalIntegrable _ _)
    ((jInt_cont (n+2) x).intervalIntegrable _ _),jInt_integral,jInt_integral] at H
  exact H

theorem allJ0_der(x:ℝ):HasDerivAt (allJ 0) (-(2*allJ 1 x)) x:=by
  have H:=allJ_derivative 0 x
  have E:jDiff 0 x=(fun θ=> (-2)*jInt 1 x θ):=by
    funext θ
    unfold jDiff jInt evenWave phaseSign
    norm_num;ring
  rw [E,intervalIntegral.integral_const_mul,jInt_integral] at H
  convert H using 1 <;> ring

#print axioms allJ_der_adjacent
#print axioms allJ0_der
end AdS5CFT4.Perturbative.BES
