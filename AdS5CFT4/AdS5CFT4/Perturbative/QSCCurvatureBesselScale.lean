import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact scaled I_{2k+1}(2c)/c, c=2πg, and
(I₁−I₃)/c. These are literal positive Bessel power series;
the recurrence is independently proved coefficientwise,
not assumed from an interpolating curvature formula. At
c=0 the rescaled denominator is positive, removing the
seeming small-coupling division by zero. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Real Filter Set
open scoped Topology

def oddTerm(c:ℝ)(k m:ℕ):ℝ:=c^(2*m+2*k)/((m.factorial:ℝ)*(m+2*k+1).factorial)
def dTerm(c:ℝ)(m:ℕ):ℝ:=2*c^(2*m)/((m.factorial:ℝ)*(m+2).factorial)
def oddScaled(c:ℝ)(k:ℕ):ℝ:=∑'m:ℕ,oddTerm c k m
def scale(c:ℝ):ℝ:=∑'m:ℕ,dTerm c m

theorem odd_nonneg(c:ℝ)(k m:ℕ):0≤oddTerm c k m:=by
  unfold oddTerm
  rw [show 2*m+2*k=2*(m+k) by omega,pow_mul]
  positivity

theorem d_nonneg(c:ℝ)(m:ℕ):0≤dTerm c m:=by
  unfold dTerm
  rw [pow_mul]
  positivity

theorem odd_bound{c R:ℝ}(H:|c|≤R)(k m:ℕ):
    ‖oddTerm c k m‖≤(R^2)^m/(m.factorial:ℝ)*((R^2)^k/(k.factorial:ℝ)):=by
  rw [Real.norm_eq_abs,abs_of_nonneg (odd_nonneg c k m)]
  unfold oddTerm
  rw [show 2*m+2*k=2*(m+k) by omega,pow_mul]
  have N:0≤R:=le_trans (abs_nonneg _) H
  have E:c^2≤R^2:=by rw [←sq_abs];nlinarith [abs_nonneg c]
  have A:0≤c^2:=sq_nonneg _
  have B:(k.factorial:ℝ)≤((m+2*k+1).factorial:ℝ):=by
    exact_mod_cast Nat.factorial_le (show k≤m+2*k+1 by omega)
  calc
    _≤(R^2)^(m+k)/((m.factorial:ℝ)*(m+2*k+1).factorial):=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ A E _) (by positivity)
    _≤(R^2)^(m+k)/((m.factorial:ℝ)*k.factorial):=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left B (by positivity))
    _=_:=by rw [pow_add];ring

theorem d_bound{c R:ℝ}(H:|c|≤R)(m:ℕ):‖dTerm c m‖≤2*(R^2)^m/(m.factorial:ℝ):=by
  rw [Real.norm_eq_abs,abs_of_nonneg (d_nonneg c m)]
  unfold dTerm
  rw [pow_mul]
  have E:c^2≤R^2:=by rw [←sq_abs];nlinarith [abs_nonneg c]
  calc
    _≤2*(R^2)^m/((m.factorial:ℝ)*(m+2).factorial):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) E _) (by norm_num)) (by positivity)
    _≤_:=by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have H:(1:ℝ)≤((m+2).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos _
      simpa using mul_le_mul_of_nonneg_left H (show 0≤(m.factorial:ℝ) by positivity)

theorem odd_summable(c:ℝ)(k:ℕ):Summable (oddTerm c k):=by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|c|^2)).mul_right ((|c|^2)^k/(k.factorial:ℝ)))
  intro m
  exact odd_bound le_rfl k m

theorem d_summable(c:ℝ):Summable (dTerm c):=by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|c|^2)).mul_left 2)
  intro m
  simpa only [mul_div_assoc] using d_bound (c:=c) le_rfl m

theorem scale_pos(c:ℝ):0<scale c:=by
  unfold scale
  rw [(d_summable c).tsum_eq_zero_add]
  have E:0≤∑'m:ℕ,dTerm c (m+1):=tsum_nonneg (fun _=>d_nonneg _ _)
  rw [show dTerm c 0=1 by norm_num [dTerm]]
  linarith

theorem scale_continuousOn(R:ℝ)(H:0≤R):ContinuousOn scale (Icc (-R) R):=by
  unfold scale
  apply continuousOn_tsum (fun m=>(by unfold dTerm;fun_prop :Continuous (fun c=>dTerm c m)).continuousOn)
    ((Real.summable_pow_div_factorial (R^2)).mul_left 2)
  intro m c P
  simpa only [mul_div_assoc] using d_bound (abs_le.mpr P) m

theorem odd_continuousOn(R:ℝ)(H:0≤R)(k:ℕ):ContinuousOn (fun c=>oddScaled c k) (Icc (-R) R):=by
  unfold oddScaled
  apply continuousOn_tsum (fun m=>(by unfold oddTerm;fun_prop:Continuous (fun c=>oddTerm c k m)).continuousOn)
    ((Real.summable_pow_div_factorial (R^2)).mul_right ((R^2)^k/(k.factorial:ℝ)))
  intro m c P
  exact odd_bound (abs_le.mpr P) k m

theorem step_coeff(c:ℝ)(m:ℕ):
    oddTerm c 0 (m+1)-oddTerm c 1 m=dTerm c (m+1):=by
  unfold oddTerm dTerm
  rw [show 2*(m+1)+2*0=2*m+2 by omega,show 2*(m+1)=2*m+2 by omega]
  simp only [mul_one,mul_zero,zero_add,add_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have H:(m.factorial:ℝ)≠0:=by positivity
  field_simp
  <;> ring

theorem exact_scale_recurrence(c:ℝ):oddScaled c 0-oddScaled c 1=scale c:=by
  unfold oddScaled scale
  rw [(odd_summable c 0).tsum_eq_zero_add,(d_summable c).tsum_eq_zero_add]
  have A:Summable (fun m=>oddTerm c 0 (m+1)):=(summable_nat_add_iff 1).mpr (odd_summable c 0)
  have E:((∑'m:ℕ,oddTerm c 0 (m+1))-∑'m:ℕ,oddTerm c 1 m)=
      ∑'m:ℕ,dTerm c (m+1):=by
    rw [←A.tsum_sub (odd_summable c 1)]
    exact tsum_congr (step_coeff c)
  rw [show oddTerm c 0 0=1 by norm_num [oddTerm],show dTerm c 0=1 by norm_num [dTerm]]
  linarith

theorem scale_zero:scale 0=1:=by
  unfold scale
  rw [tsum_eq_single 0]
  · norm_num [dTerm]
  · intro m M
    have H:2*m≠0:=by omega
    simp [dTerm,zero_pow H]

theorem odd_zero(k:ℕ):oddScaled 0 k=if k=0 then 1 else 0:=by
  unfold oddScaled
  rw [tsum_eq_single 0]
  · cases k <;>simp [oddTerm,zero_pow]
  · intro m H
    have E:2*m+2*k≠0:=by omega
    simp [oddTerm,zero_pow E]

#print axioms exact_scale_recurrence
#print axioms scale_pos
#print axioms odd_zero
end AdS5CFT4.Perturbative.QSC.Curvature
