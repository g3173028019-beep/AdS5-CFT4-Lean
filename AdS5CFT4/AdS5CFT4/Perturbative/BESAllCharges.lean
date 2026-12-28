import AdS5CFT4.Perturbative.BESPhysicalCharges
/-! # Actual all positive Zhukovsky charges in the physical short module.
Every finite real momentum and coupling has inverse spectral modulus
strictly smaller than one, including the continuous zero-momentum
value. This verifies the geometric decay required for the full
physical BES charge series, rather than assuming arbitrary independent
spectral variables lie in that domain. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MagnonRep
set_option backward.isDefEq.respectTransparency false
def amplitude (g p:ℝ):ℝ:=g*ρ g p
def chargeC (g p:ℝ) (n:ℕ):ℂ:=(I/((n+1:ℕ):ℂ))*((invPlus g p)^(n+1)-(invMinus g p)^(n+1))
def chargeReal (g p:ℝ) (n:ℕ):ℝ:=2*(amplitude g p)^(n+1)*Real.sin (((n:ℝ)+1)*(p/2))/((n:ℝ)+1)
theorem phase_nat_power (p:ℝ) (n:ℕ):phase p^n=phase ((n:ℝ)*p):=by
  induction n with
  | zero=>simp [phase]
  | succ n H=>rw [pow_succ,H,Nat.cast_succ,add_mul,one_mul,phase_add]
theorem allCharge_actual (g p:ℝ) (n:ℕ):chargeC g p n=((chargeReal g p n:ℝ):ℂ):=by
  have N:((n+1:ℕ):ℂ)≠0:=by exact_mod_cast (show n+1≠0 by omega)
  unfold chargeC invPlus invMinus
  rw [mul_pow,mul_pow,phase_nat_power,phase_nat_power]
  push_cast
  have E:((n:ℝ)+1)*(-(p/2))= -(((n:ℝ)+1)*(p/2)):=by ring
  rw [E]
  calc _=(((g*ρ g p:ℝ):ℂ)^((n+1:ℕ)) / ((n:ℂ)+1))*
      (I*(phase (-(((n:ℝ)+1)*(p/2)))-phase (((n:ℝ)+1)*(p/2)))):=by push_cast;rw [mul_pow];ring
       _=_:=by rw [phase_sine];unfold chargeReal amplitude;push_cast;ring
theorem charge_real0 (g p:ℝ):chargeReal g p 0=(q2 g p).re:=by
  have A:=congrArg Complex.re (allCharge_actual g p 0)
  simpa [chargeC,q2] using A.symm
theorem charge_real1 (g p:ℝ):chargeReal g p 1=(q3 g p).re:=by
  have A:=congrArg Complex.re (allCharge_actual g p 1)
  simpa [chargeC,q3] using A.symm
theorem amplitude_abs_lt_one (g p:ℝ):|amplitude g p|<1:=by
  have H:0<1+energy g p:=by linarith [energy_pos g p]
  have E:energy g p^2=1+(4*g*Real.sin (p/2))^2:=by
    unfold energy;rw [Real.sq_sqrt (by positivity)];ring
  have B:|4*g*Real.sin (p/2)|<energy g p:=by
    rw [←sq_lt_sq₀ (abs_nonneg _) (energy_pos g p).le,sq_abs,E]
    linarith
  have V:amplitude g p=(4*g*Real.sin (p/2))/(1+energy g p):=by unfold amplitude ρ;ring
  rw [V,abs_div,abs_of_pos H,div_lt_iff₀ H]
  linarith
theorem invPlus_modulus (g p:ℝ):‖invPlus g p‖=|amplitude g p|:=by
  unfold invPlus amplitude phase
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]
theorem invMinus_modulus (g p:ℝ):‖invMinus g p‖=|amplitude g p|:=by
  unfold invMinus amplitude phase
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp_ofReal_mul_I,mul_one]
theorem all_charge_decay (g p:ℝ) (n:ℕ) (R:ℝ) (H:|amplitude g p|≤R):
    |chargeReal g p n|≤2*R^(n+1)/((n:ℝ)+1):=by
  have P:0≤R:=(abs_nonneg _).trans H
  unfold chargeReal
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),abs_pow,
    abs_of_pos (by positivity:0<(n:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _≤(2*R^(n+1))*1:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) H _) (by norm_num))
        (abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _=_:=mul_one _
end AdS5CFT4.Perturbative.BES
#print axioms AdS5CFT4.Perturbative.BES.allCharge_actual
#print axioms AdS5CFT4.Perturbative.BES.amplitude_abs_lt_one
