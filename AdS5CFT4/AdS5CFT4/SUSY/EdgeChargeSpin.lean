import AdS5CFT4.SUSY.EdgeChargeEuler

/-! # Every even spin in the maximal-charge tree OPE column
The true angular kernel was reduced to an Euler integral. Integrate its
positive Taylor expansion, with summable norms independent of the
integration point; telescope the result into actual Dolan–Osborn
collinear blocks. No large-spin extrapolation, truncation, or inverse
bootstrap of a diagonalized interaction matrix. -/
open Real MeasureTheory Filter Finset
noncomputable section
namespace AdS5CFT4.SUSY.ChargeEdge
open Hahn TwistFour MixedRow

def coef (r j:ℕ):=bin (r+3) j*mass (r+3+j) (r+3)
def term (r j:ℕ)(z x:ℝ):=bin (r+3) j*z^j*density (r+3+j) (r+3) x

theorem point (r:ℕ){z:ℝ}(p:0≤z)(h:z<1)(x:ℝ):HasSum (fun j↦term r j z x) (euler r z x):=by
  have X:‖z*sigmoid x‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg p (sigmoid_nonneg x))];exact lt_of_le_of_lt (mul_le_of_le_one_right p (sigmoid_le_one x)) h
  have H:=(hasSum_choose_mul_geometric_of_norm_lt_one (r+3) X).mul_left (density (r+3) (r+3) x)
  unfold euler;rw [div_eq_mul_one_div];apply H.congr_fun
  intro j;unfold term bin density;rw [mul_pow,pow_add (sigmoid x) (r+3) j];ring

theorem integral_terms (r j:ℕ)(z:ℝ):(∫x,term r j z x)=z^j*coef r j:=by
  unfold term coef;rw [integral_const_mul,density_mass (i:=r+3+j) (j:=r+3) (by omega) (by omega)];ring

theorem euler_sum (r:ℕ){z:ℝ}(p:0≤z)(h:z<1):HasSum (fun j↦z^j*coef r j) (∫x,euler r z x):=by
  have Z:‖z‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg p]
  have S:=((hasSum_choose_mul_geometric_of_norm_lt_one (r+3) Z).summable.mul_right (mass (r+3) (r+3)))
  have D (j:ℕ):mass (r+3+j) (r+3) ≤ mass (r+3) (r+3):=by
    rw [←density_mass (i:=r+3+j) (j:=r+3) (by omega) (by omega),←density_mass (i:=r+3) (j:=r+3) (by omega) (by omega)]
    apply integral_mono (density_int (by omega) (by omega)) (density_int (by omega) (by omega))
    intro x;unfold density;rw [pow_add (sigmoid x) (r+3) j]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr (sigmoid_le_one x)) _)
    exact mul_le_of_le_one_right (pow_nonneg (sigmoid_nonneg x) _) (pow_le_one₀ (sigmoid_nonneg x) (sigmoid_le_one x))
  have I:Summable (fun j:ℕ↦∫x,‖term r j z x‖):=by
    apply Summable.of_nonneg_of_le (fun _↦integral_nonneg (fun _↦norm_nonneg _)) _ S
    intro j;have P (x:ℝ):0≤term r j z x:=by unfold term bin;positivity [density_pos (r+3+j) (r+3) x]
    simp only [Real.norm_eq_abs,abs_of_nonneg (P _),integral_terms];unfold coef
    rw [←mul_assoc,mul_comm (z^j)];exact mul_le_mul_of_nonneg_left (D j) (by unfold bin;positivity)
  have T:=hasSum_integral_of_summable_integral_norm (fun j↦(density_int (i:=r+3+j) (j:=r+3) (by omega) (by omega)).const_mul (bin (r+3) j*z^j)) I
  change HasSum (fun j↦∫x,term r j z x) (∫x,∑'j,term r j z x) at T
  simp_rw [(point r p h _).tsum_eq,integral_terms] at T;exact T

theorem gf (n:ℕ):Gamma ((n+1:ℕ):ℝ)=fac n:=by rw [Nat.cast_succ,Real.Gamma_nat_eq_factorial];rfl

theorem coefficient (r j:ℕ):10*(r+3:ℝ)*coef r j=carry r j:=by
  have F:bin (r+3) j*fac j*fac (r+3)=fac (j+(r+3)):=by
    unfold bin fac;exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j (r+3)
  have T:bin (r+3) j=fac (r+j+3)/(fac j*fac (r+3)):=by
    rw [show r+j+3=j+(r+3) by omega];apply (eq_div_iff (by unfold fac;positivity)).mpr;linear_combination F
  have K:fac (r+j+3)=((r:ℝ)+j+3)*fac (r+j+2):=by rw [show r+j+3=(r+j+2)+1 by omega,fs];push_cast;ring
  have L:fac (r+3)=((r:ℝ)+3)*fac (r+2):=by rw [show r+3=(r+2)+1 by omega,fs];push_cast;ring
  unfold coef mass carry
  rw [T,←Nat.cast_add,show r+3+j=r+j+2+1 by omega,gf,show r+3=(r+2)+1 by omega,gf,
    show (r+j+2+1)+(r+2+1)=(2*r+j+5)+1 by omega,gf,L,K]
  field_simp [(fp _).ne'] <;>ring

theorem whole (r:ℕ){V:ℝ}(v:0<V)(h:V≤1):
    HasSum (fun i:ℕ↦(strength r/(10*((r:ℝ)+3))*head (r+2*i)*collinear r (2*i) (1-V):ℝ)) (row r V).re:=by
  have p:0≤1-V:=by linarith
  have d:1-V<1:=by linarith
  have T:=(euler_sum r p d).mul_left (10*((r:ℝ)+3))
  have E (n:ℕ):10*((r:ℝ)+3)*((1-V)^n*coef r n)=(1-V)^n*carry r n:=by rw [←coefficient];ring
  simp_rw [E] at T
  have H:=(full_tower r p d T).mul_left (strength r/(10*((r:ℝ)+3)))
  rw [original_row v];simp only [Complex.ofReal_re]
  convert H using 1
  · ext i;ring
  · field_simp <;>ring

#print axioms whole
end AdS5CFT4.SUSY.ChargeEdge
