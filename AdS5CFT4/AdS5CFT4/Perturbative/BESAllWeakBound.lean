import AdS5CFT4.Perturbative.BESAllPhase
/-! # Uniform order-three bound for the complete physical coefficients.
Parity of the actual BES coefficient removes every equal-parity pair.
One of the two surviving ordinary Bessel modes is even and therefore
quadratic in its argument. Uniformity in both orders is essential for
controlling the previously unsummed higher-charge phase. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
theorem allJ_even_quad (n:ℕ) (N:0<n) (E:n%2=0) (x:ℝ):|allJ n x|≤2*x^2:=by
  rw [all_shifted n N,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos pi_pos,←Real.norm_eq_abs]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π) (C:=2*x^2)
    (f:=fun θ=>cos ((n:ℝ)*θ)*shiftedWave n x θ) (fun θ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      have F:|shiftedWave n x θ|≤2*x^2:=by simpa [shiftedWave,E] using cos_deficit x θ
      exact (mul_le_mul (abs_cos_le_one _) F (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  calc _≤(1/π)*(2*x^2*|π-0|):=mul_le_mul_of_nonneg_left H (by positivity)
       _=_:=by rw [sub_zero,abs_of_pos pi_pos];field_simp
theorem coefficient_parity (g:ℝ) (n m:ℕ) (E:n%2=m%2):allCoefficient g n m=0:=by
  let k:ℤ:=((m:ℤ)-(n:ℤ))/2
  have K:(m:ℤ)-(n:ℤ)=2*k:=by unfold k;omega
  have H:(m:ℝ)-(n:ℝ)=2*(k:ℝ):=by exact_mod_cast K
  have P:π*((m:ℝ)-n-1)/2=(k:ℝ)*π-π/2:=by rw [H];ring
  unfold allCoefficient;rw [P,cos_sub,cos_pi_div_two,sin_pi_div_two,sin_int_mul_pi];ring
theorem kernel_odd_even_bound (g:ℝ) (n m:ℕ) (H:n%2≠m%2) {t:ℝ} (T:0<t):
    ‖allKernel g n m t‖≤4*|g|^3*boseMoment 2 t:=by
  have P:0<t*(exp t-1):=mul_pos T (sub_pos.mpr (one_lt_exp_iff.mpr T))
  have A:|allJ (n+1) (g*t)| *|allJ (m+1) (g*t)|≤4*|g*t|^3:=by
    by_cases E:(n+1)%2=0
    · calc _≤(2*(g*t)^2)*(2*|g*t|):=mul_le_mul (allJ_even_quad _ (by omega) E _) (allJ_small _ (by omega) _) (abs_nonneg _) (by positivity)
           _=_:=by rw [←sq_abs (g*t)];ring
    · have M:(m+1)%2=0:=by omega
      calc _≤(2*|g*t|)*(2*(g*t)^2):=mul_le_mul (allJ_small _ (by omega) _) (allJ_even_quad _ (by omega) M _) (abs_nonneg _) (by positivity)
           _=_:=by rw [←sq_abs (g*t)];ring
  unfold allKernel
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos P]
  calc
    _≤(4*|g*t|^3)/(t*(exp t-1)):=div_le_div_of_nonneg_right A P.le
    _=_:=by
      unfold boseMoment
      rw [abs_mul,abs_of_pos T]
      field_simp [T.ne',(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'] <;>ring
theorem coefficient_cubic_bound (g:ℝ) (n m:ℕ):
    |allCoefficient g n m|≤16*|g|^3*((n:ℝ)+1)*((m:ℝ)+1)*zeta 3:=by
  have Z:0≤zeta 3:=(zetaPos (by decide)).le
  by_cases H:n%2=m%2
  · rw [coefficient_parity g n m H,abs_zero];positivity
  have E:∀ᵐ t:ℝ ∂volume.restrict (Ioi 0),‖allKernel g n m t‖≤4*|g|^3*boseMoment 2 t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T;exact kernel_odd_even_bound _ _ _ H T
  have F:=norm_integral_le_of_norm_le ((bose_L1 2 (by decide)).const_mul (4*|g|^3)) E
  rw [Real.norm_eq_abs,integral_const_mul,bose_eval 2 (by decide)] at F
  unfold allCoefficient
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤2*((n:ℝ)+1)*((m:ℝ)+1))]
  calc
    _≤(2*((n:ℝ)+1)*((m:ℝ)+1)*1)*(4*|g|^3*((Nat.factorial 2:ℝ)*zeta 3)):=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)) F (abs_nonneg _) (by positivity)
    _=_:=by norm_num;ring
theorem allTerm_cubic_bound (g p q:ℝ) (k:ℕ×ℕ):
    |allTerm g p q k|≤128*|g|^3*zeta 3*(chargeRadius g p q)^(k.1+1)*(chargeRadius g p q)^(k.2+1):=by
  have R:=chargeRadius_nonneg g p q
  have Z:0≤zeta 3:=(zetaPos (by decide)).le
  rcases k with ⟨n,m⟩
  unfold allTerm
  dsimp only
  split
  · rw [abs_mul]
    calc
      _≤(16*|g|^3*((n:ℝ)+1)*((m:ℝ)+1)*zeta 3)*
        (8*(chargeRadius g p q)^(n+1)*(chargeRadius g p q)^(m+1)/(((n:ℝ)+1)*((m:ℝ)+1))):=by
        exact mul_le_mul (coefficient_cubic_bound _ _ _) (chargeWedge_bound _ _ _ _ _) (abs_nonneg _) (by positivity)
      _=_:=by field_simp <;>ring
  · rw [abs_zero];positivity
theorem amplitude_small (g p:ℝ):|amplitude g p|≤4*|g|:=by
  have E:0<1+MagnonRep.energy g p:=by linarith [MagnonRep.energy_pos g p]
  have V:amplitude g p=(4*g*Real.sin (p/2))/(1+MagnonRep.energy g p):=by unfold amplitude ρ;ring
  rw [V,abs_div,abs_of_pos E,div_le_iff₀ E,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4)]
  calc _≤4*|g| *1:=mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)
       _≤_:=mul_le_mul_of_nonneg_left (by linarith [MagnonRep.energy_pos g p]) (by positivity)
theorem radius_small (g p q:ℝ):chargeRadius g p q≤4*|g|:=max_le (amplitude_small _ _) (amplitude_small _ _)
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.coefficient_cubic_bound
