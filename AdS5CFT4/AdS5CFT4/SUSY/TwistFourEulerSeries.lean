import AdS5CFT4.SUSY.TwistFourTelescope

/-! # Convergent Taylor series of the actual rational exchange integral
The leading-twist profile from the rational, pole-containing amplitude
has Taylor coefficients obtained by integrating the ₂F₁(4,3;6;z)
Euler measure, before resolving the even-spin sum. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace AdS5CFT4.SUSY.TwistFour
open Hahn PositiveBlock

def eTerm (m:ℕ)(z x:ℝ):=bin 3 m*z^m*density (3+m) 3 x
def eCoeff (m:ℕ):=bin 3 m*mass (3+m) 3

theorem eTerm_n (m:ℕ){z:ℝ}(h:0≤z)(x:ℝ):0≤eTerm m z x:=by unfold eTerm bin;positivity [density_pos (3+m) 3 x]
theorem eTerm_i (m:ℕ)(z:ℝ):Integrable (eTerm m z):=(density_int (i:=3+m) (j:=3) (by omega) (by decide)).const_mul _
theorem eTerm_m (m:ℕ)(z:ℝ):∫x,eTerm m z x=z^m*eCoeff m:=by
  unfold eTerm eCoeff;rw [integral_const_mul,density_mass (i:=3+m) (j:=3) (by omega) (by decide)];ring

theorem eSeries {z:ℝ}(Z:0≤z)(D:z<1)(x:ℝ):HasSum (fun m↦eTerm m z x) (sgEuler z x):=by
  have N:‖z*sigmoid x‖<1:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg Z (sigmoid_nonneg x))]
    exact lt_of_le_of_lt (mul_le_of_le_one_right Z (sigmoid_le_one x)) D
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one 3 N).mul_left (density 3 3 x)
  unfold sgEuler;rw [div_eq_mul_one_div];apply H.congr_fun;intro m
  unfold eTerm bin density;rw [mul_pow,pow_add];ring

theorem eMass_bound (m:ℕ):mass (3+m) 3≤mass 3 3:=by
  rw [←density_mass (i:=3+m) (j:=3) (by omega) (by decide),←density_mass (i:=3) (j:=3) (by decide) (by decide)]
  apply integral_mono (density_int (by omega) (by decide)) (density_int (by decide) (by decide))
  intro x;unfold density;rw [pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity [sigmoid_nonneg x]) (pow_le_one₀ (sigmoid_nonneg x) (sigmoid_le_one x))) (by positivity [sub_pos.mpr (sigmoid_lt_one x)])

theorem eIntegral {z:ℝ}(Z:0≤z)(D:z<1):
    HasSum (fun m↦z^m*eCoeff m) (∫x,sgEuler z x):=by
  have N:‖z‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg Z]
  have major:=((hasSum_choose_mul_geometric_of_norm_lt_one 3 N).summable.mul_right (mass 3 3))
  have I:Summable (fun m:ℕ↦∫x,‖eTerm m z x‖):=by
    apply Summable.of_nonneg_of_le (fun m↦integral_nonneg (fun x↦norm_nonneg _)) _ major
    intro m;simp only [Real.norm_eq_abs,abs_of_nonneg (eTerm_n m Z _),eTerm_m]
    unfold eCoeff;rw [←mul_assoc,mul_comm (z^m)];exact mul_le_mul_of_nonneg_left (eMass_bound m) (by unfold bin;positivity)
  have J:=hasSum_integral_of_summable_integral_norm (fun m↦eTerm_i m z) I
  simp_rw [(eSeries Z D _).tsum_eq,eTerm_m] at J;exact J

theorem e_read (n:ℕ):30*eCoeff n=carry 0 n:=by
  have T:bin 3 n*fac 3*fac n=fac (n+3):=by
    unfold bin fac;rw [mul_right_comm];exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n 3
  have G:Gamma ((3+n:ℕ):ℝ)=fac (n+2):=by
    rw [show 3+n=(n+2)+1 by omega,Nat.cast_succ,Real.Gamma_nat_eq_factorial];rfl
  have W:Gamma (↑(3+n:ℕ)+(3:ℕ):ℝ)=fac (n+5):=by
    rw [←Nat.cast_add,show (3+n)+3=n+5+1 by omega,Nat.cast_succ,Real.Gamma_nat_eq_factorial];rfl
  unfold eCoeff mass carry;rw [G,W];simp only [Nat.zero_add,Nat.cast_zero,zero_add,Nat.mul_zero,show Gamma ↑(3:ℕ)=2 by norm_num [show ((3:ℕ):ℝ)=((2:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial]]
  have K:fac (n+3)=(n+3:ℝ)*fac (n+2):=by rw [show n+3=(n+2)+1 by omega,fs];push_cast;ring
  rw [show fac 3=6 from rfl] at T
  field_simp [(fp _).ne'] at *
  linear_combination (norm:=ring_nf) (20*(n+3:ℝ)*fac (n+2))*T-(20*fac (n+3))*K

#print axioms eIntegral
#print axioms e_read
end AdS5CFT4.SUSY.TwistFour
