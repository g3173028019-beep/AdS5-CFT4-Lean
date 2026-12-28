import AdS5CFT4.Localization.WallHyper
/-! # Logistic derivative Fourier transform on the real line
Reconstruction of the lost proof: change variables y=sigmoid x, giving
the ordinary beta integral B(1+ip,1-ip); evaluate by Gamma reflection.
Only the real-line complex transform is used, no physical S-duality. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallLogistic
open AdS4CFT3.Oscillatory AdS4CFT3.QuantumGas
def L (x:ℝ):=sigmoid x*(1-sigmoid x)
theorem positive (x:ℝ):0<L x:=mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))
theorem logistic (x:ℝ):L x=boltz x^2:=by
  unfold L boltz;simp_rw [sigmoid_def]
  have V:Real.exp x=Real.exp (x/2)^2:=by rw [sq,←exp_add];congr 1;ring
  rw [cosh_eq,exp_neg,exp_neg,V]
  field_simp [Real.exp_ne_zero];ring
theorem L1:Integrable L:=by
  rw [show L=fun x ↦boltz x^2 from funext logistic]
  apply boltz_integrable.mono'
  · exact (show Continuous (fun x:ℝ ↦boltz x^2) by unfold boltz;fun_prop (disch:=intro;positivity)).aestronglyMeasurable
  · apply ae_of_all;intro x
    have H:0<boltz x:=by unfold boltz;positivity
    have Q:boltz x≤1:=by unfold boltz;apply inv_le_one_of_one_le₀;nlinarith [one_le_cosh (x/2)]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];nlinarith [mul_le_mul_of_nonneg_left Q H.le]
private def freq (p:ℝ):ℂ:=1+(p:ℂ)*Complex.I
private theorem pull (p x:ℝ):
    let y:=sigmoid x
    (y*(1-y)) • ((y:ℂ)^(freq p-1)*(1-(y:ℂ))^((2-freq p)-1))=(L x:ℂ)*char p x:=by
  let y:=sigmoid x
  let w:=1-y
  have hy:0<y:=sigmoid_pos _
  have hw:0<w:=sub_pos.mpr (sigmoid_lt_one _)
  have hrel:y*exp (-x)=w:=(sigmoid_mul_rexp_neg x).trans (sigmoid_neg x)
  have hlog:log y=log w+x:=by
    have H:=congrArg log hrel
    rw [log_mul hy.ne' (exp_pos _).ne',log_exp] at H;linarith
  change (y*w) • ((y:ℂ)^(freq p-1)*(1-(y:ℂ))^((2-freq p)-1))=_
  rw [show (1-(y:ℂ))=(w:ℂ) by dsimp [w];push_cast;rfl,
      Complex.real_smul,Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),←Complex.ofReal_log hy.le,
      ←Complex.ofReal_log hw.le,←Complex.exp_add]
  have X:Complex.log (y:ℂ)=(log y:ℂ):=(Complex.ofReal_log hy.le).symm
  have V:Complex.exp ((↑(log y)* (freq p-1)) + (↑(log w)*((2-freq p)-1)))=char p x:=by
    unfold char freq;congr 1;rw [hlog];push_cast;ring
  rw [V];rfl
theorem transform {p:ℝ}(P:p≠0):
    (∫x:ℝ,(L x:ℂ)*char p x)=((π*p/sinh (π*p):ℝ):ℂ):=by
  let a:=freq p
  let g(y:ℝ):ℂ:=(y:ℂ)^(a-1)*(1-(y:ℂ))^((2-a)-1)
  have hsubst:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _ ↦(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at hsubst
  have B:(∫x:ℝ,(L x:ℂ)*char p x)=Complex.betaIntegral a (2-a):=by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _=∫x:ℝ,(sigmoid x*(1-sigmoid x)) • g (sigmoid x):=integral_congr_ae (.of_forall fun x ↦(pull p x).symm)
         _=_:=hsubst.symm
  have A:0<a.re:=by norm_num [a,freq,Complex.add_re,Complex.mul_re]
  have D:0<(2-a).re:=by norm_num [a,freq,Complex.add_re,Complex.sub_re,Complex.mul_re]
  have H:=Complex.Gamma_mul_Gamma_eq_betaIntegral A D
  rw [show a+(2-a)=2 by ring,show Complex.Gamma (2:ℂ)=1 by simpa using Complex.Gamma_nat_eq_factorial 1] at H
  simp only [mul_one,one_mul] at H
  have U:(p:ℂ)*Complex.I≠0:=mul_ne_zero (by exact_mod_cast P) Complex.I_ne_zero
  have S:Complex.sin ((π:ℂ)*((p:ℂ)*Complex.I))=Complex.I*(sinh (π*p):ℂ):=by
    rw [show (π:ℂ)*((p:ℂ)*Complex.I)=((π*p:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.sin_mul_I,←Complex.ofReal_sinh];ring
  have J:Complex.Gamma a*Complex.Gamma (2-a)=((π*p/sinh (π*p):ℝ):ℂ):=by
    unfold a freq
    rw [add_comm 1,Complex.Gamma_add_one _ U,show (2:ℂ)-((p:ℂ)*Complex.I+1)=1-(p:ℂ)*Complex.I by ring]
    rw [mul_assoc,Complex.Gamma_mul_Gamma_one_sub,S]
    push_cast
    have V:(sinh (π*p):ℂ)≠0:=by exact_mod_cast mt sinh_eq_zero.mp (mul_ne_zero pi_ne_zero P)
    field_simp [V,Complex.I_ne_zero]
  rw [B,←H,J]
#print axioms transform
end AdS5CFT4.Localization.WallLogistic
