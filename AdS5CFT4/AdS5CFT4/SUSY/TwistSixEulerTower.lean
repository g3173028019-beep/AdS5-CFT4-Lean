import AdS5CFT4.SUSY.TwistSixOffDiagonalRow

/-! # Convergent Euler series of the independent 2233 tree integral
Obtain the Taylor row by a positive dominated sum on the full logistic
line and identify its factorials with the index-one endpoint of the
same spin telescope used for twist four. No guessed spin truncation. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace AdS5CFT4.SUSY.MixedRow
open Hahn TwistFour

def betaCoef (n:ℕ):=bin 4 n*mass (4+n) 4
def betaTerm (n:ℕ)(z x:ℝ):=bin 4 n*z^n*density (4+n) 4 x

theorem point_sum {z:ℝ}(p:0≤z)(h:z<1)(x:ℝ):HasSum (fun n↦betaTerm n z x) (integrand z x):=by
  have X:‖z*sigmoid x‖<1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p (sigmoid_nonneg x))]
    exact lt_of_le_of_lt (mul_le_of_le_one_right p (sigmoid_le_one x)) h
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 4 X).mul_left (density 4 4 x)
  unfold integrand;rw [div_eq_mul_one_div];apply H.congr_fun
  intro n;unfold betaTerm bin density;rw [mul_pow,pow_add];ring

theorem beta_pos (n:ℕ){z:ℝ}(p:0≤z)(x:ℝ):0≤betaTerm n z x:=by
  unfold betaTerm bin;positivity [density_pos (4+n) 4 x]

theorem beta_mass (n:ℕ)(z:ℝ):(∫x,betaTerm n z x)=z^n*betaCoef n:=by
  unfold betaCoef betaTerm;rw [integral_const_mul,density_mass (i:=4+n) (j:=4) (by omega) (by decide)];ring

theorem m_bound (n:ℕ):mass (4+n) 4≤mass 4 4:=by
  rw [←density_mass (i:=4+n) (j:=4) (by omega) (by decide),←density_mass (i:=4) (j:=4) (by decide) (by decide)]
  apply integral_mono (density_int (by omega) (by decide)) (density_int (by decide) (by decide))
  intro x;unfold density;rw [pow_add]
  gcongr;exact mul_le_of_le_one_right (pow_nonneg (sigmoid_nonneg x) _) (pow_le_one₀ (sigmoid_nonneg x) (sigmoid_le_one x))

theorem integrated_series {z:ℝ}(p:0≤z)(h:z<1):
    HasSum (fun n↦z^n*betaCoef n) (∫x,integrand z x):=by
  have Z:‖z‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg p]
  have S:=((hasSum_choose_mul_geometric_of_norm_lt_one 4 Z).summable.mul_right (mass 4 4))
  have I:Summable (fun n:ℕ↦∫x,‖betaTerm n z x‖):=by
    apply Summable.of_nonneg_of_le (fun n↦integral_nonneg (fun x↦norm_nonneg _)) _ S
    intro n;simp only [Real.norm_eq_abs,abs_of_nonneg (beta_pos n p _),beta_mass]
    unfold betaCoef;rw [←mul_assoc,mul_comm (z^n)];exact mul_le_mul_of_nonneg_left (m_bound n) (by unfold bin;positivity)
  have T:=hasSum_integral_of_summable_integral_norm (fun n↦(density_int (i:=4+n) (j:=4) (by omega) (by decide)).const_mul (bin 4 n*z^n)) I
  change HasSum (fun n↦∫x,betaTerm n z x) (∫x,∑'n,betaTerm n z x) at T
  simp_rw [(point_sum p h _).tsum_eq,beta_mass] at T;exact T

theorem coefficient (n:ℕ):40*betaCoef n=carry 1 n:=by
  have T:bin 4 n*fac 4*fac n=fac (n+4):=by
    unfold bin fac;rw [mul_right_comm];exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n 4
  have G:Gamma ((4+n:ℕ):ℝ)=fac (n+3):=by rw [show 4+n=(n+3)+1 by omega,Nat.cast_succ,Real.Gamma_nat_eq_factorial];rfl
  have W:Gamma (↑(4+n:ℕ)+(4:ℕ):ℝ)=fac (n+7):=by rw [←Nat.cast_add,show (4+n)+4=n+7+1 by omega,Nat.cast_succ,Real.Gamma_nat_eq_factorial];rfl
  unfold betaCoef mass carry;rw [G,W]
  simp only [Nat.cast_one,show 1+n+3=n+4 by omega,show 2*1+n+5=n+7 by omega,
    show Gamma (↑(4:ℕ):ℝ)=6 by norm_num [show ((4:ℕ):ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]]
  have K:fac (n+4)=(n+4:ℝ)*fac (n+3):=by rw [show n+4=(n+3)+1 by omega,fs];push_cast;ring
  rw [show fac 4=24 from rfl] at T
  field_simp [(fp _).ne'] at *
  linear_combination (norm:=ring_nf) (20*(n+4:ℝ)*fac (n+3))*T-(20*fac (n+4))*K

#print axioms integrated_series
#print axioms coefficient
end AdS5CFT4.SUSY.MixedRow
