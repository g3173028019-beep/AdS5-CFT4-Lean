import AdS5CFT4.Perturbative.FluxTubeTwoScalarLaplace
/-! Literal double rapidity transform. The difference of the two
tanh weighted Born factors yields exactly the relative-frequency
factor t, with both absolute product integrability and actual
center-of-mass Fourier factors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube
open Real MeasureTheory Filter
open scoped ENNReal

abbrev pairMeasure:Measure (ℝ×ℝ):=volume.prod volume

def signedPair(p:ℝ×ℝ):ℂ:=tanhWeight p.1*bornWeight p.2-bornWeight p.1*tanhWeight p.2

theorem signedPair_norm(p:ℝ×ℝ):‖signedPair p‖≤2*(‖bornWeight p.1‖*‖bornWeight p.2‖):=by
  unfold signedPair
  calc
    _≤‖tanhWeight p.1*bornWeight p.2‖+‖bornWeight p.1*tanhWeight p.2‖:=norm_sub_le _ _
    _≤‖bornWeight p.1‖*‖bornWeight p.2‖+‖bornWeight p.1‖*‖bornWeight p.2‖:=by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (tanhWeight_norm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (tanhWeight_norm _) (norm_nonneg _))
    _=_:=by ring

theorem signedPair_L1:Integrable signedPair pairMeasure:=by
  apply ((bornWeight_L1.norm.mul_prod bornWeight_L1.norm).const_mul (2:ℝ)).mono'
    (by unfold signedPair tanhWeight bornWeight;simp_rw [Real.tanh_eq_sinh_div_cosh];fun_prop)
  exact ae_of_all _ signedPair_norm

def pairPhase(σ:ℝ)(p:ℝ×ℝ):ℂ:=wave (2*(p.1+p.2)) σ

def relPhase(t:ℝ)(p:ℝ×ℝ):ℂ:=wave (p.1-p.2) t

theorem pair_phase_split(σ t:ℝ)(p:ℝ×ℝ):
    pairPhase σ p*relPhase t p=wave (2*p.1) (σ+t/2)*wave (2*p.2) (σ-t/2):=by
  unfold pairPhase relPhase wave
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  ring

def pairAmp(σ t:ℝ):ℂ:=∫p:ℝ×ℝ,signedPair p*pairPhase σ p*relPhase t p ∂pairMeasure

theorem pairAmp_L1(σ t:ℝ):Integrable (fun p=>signedPair p*pairPhase σ p*relPhase t p) pairMeasure:=by
  apply signedPair_L1.norm.mono'
    (by unfold signedPair tanhWeight bornWeight pairPhase relPhase wave;simp_rw [Real.tanh_eq_sinh_div_cosh];fun_prop)
  filter_upwards with p
  simp [norm_mul,pairPhase,relPhase,wave_norm]

theorem pairAmp_factor(σ t:ℝ):
    pairAmp σ t=tanhFourier (σ+t/2)*born (σ-t/2)-born (σ+t/2)*tanhFourier (σ-t/2):=by
  let A (u:ℝ):ℂ:=tanhWeight u*wave (2*u) (σ+t/2)
  let B (v:ℝ):ℂ:=bornWeight v*wave (2*v) (σ-t/2)
  let C (u:ℝ):ℂ:=bornWeight u*wave (2*u) (σ+t/2)
  let D (v:ℝ):ℂ:=tanhWeight v*wave (2*v) (σ-t/2)
  have E(p:ℝ×ℝ):signedPair p*pairPhase σ p*relPhase t p=A p.1*B p.2-C p.1*D p.2:=by
    rw [mul_assoc,pair_phase_split]
    unfold signedPair A B C D
    ring
  unfold pairAmp
  simp_rw [E]
  have H1:Integrable (fun p:ℝ×ℝ=>A p.1*B p.2) pairMeasure:=
    (tanh_wave_L1 _).mul_prod (born_wave_L1 _)
  have H2:Integrable (fun p:ℝ×ℝ=>C p.1*D p.2) pairMeasure:=
    (born_wave_L1 _).mul_prod (tanh_wave_L1 _)
  rw [integral_sub H1 H2,integral_prod_mul A B,integral_prod_mul C D]
  rfl

theorem pairAmp_value(σ t:ℝ):
    pairAmp σ t=(2*(t:ℂ)*Complex.I/(π:ℂ))*((profile (σ+t/2)*profile (σ-t/2):ℝ):ℂ):=by
  rw [pairAmp_factor,tanh_fourier_actual,tanh_fourier_actual,actual_tree_measure,actual_tree_measure]
  push_cast
  ring

theorem sine_wave_difference(d t:ℝ):
    (sin (d*t):ℂ)=(wave d t-wave d (-t))/(2*Complex.I):=by
  unfold wave
  have A:Complex.I*((d*t:ℝ):ℂ)=((d*t:ℝ):ℂ)*Complex.I:=mul_comm _ _
  have B:Complex.I*((d*(-t):ℝ):ℂ)=(-((d*t:ℝ):ℂ))*Complex.I:=by push_cast;ring
  rw [A,B,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_sin]
  field_simp [Complex.I_ne_zero]
  ring

def sineAmp(σ t:ℝ):ℂ:=∫p:ℝ×ℝ,signedPair p*pairPhase σ p*(sin ((p.1-p.2)*t):ℂ) ∂pairMeasure

theorem sineAmp_L1(σ t:ℝ):Integrable (fun p=>signedPair p*pairPhase σ p*(sin ((p.1-p.2)*t):ℂ)) pairMeasure:=by
  apply signedPair_L1.norm.mono'
    (by unfold signedPair tanhWeight bornWeight pairPhase wave;simp_rw [Real.tanh_eq_sinh_div_cosh];fun_prop)
  filter_upwards with p
  rw [norm_mul,norm_mul,pairPhase,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

theorem sineAmp_value(σ t:ℝ):
    sineAmp σ t=(2*(t:ℂ)/(π:ℂ))*((profile (σ+t/2)*profile (σ-t/2):ℝ):ℂ):=by
  have E(p:ℝ×ℝ):signedPair p*pairPhase σ p*(sin ((p.1-p.2)*t):ℂ)=
      (signedPair p*pairPhase σ p*relPhase t p-
        signedPair p*pairPhase σ p*relPhase (-t) p)/(2*Complex.I):=by
    rw [sine_wave_difference]
    unfold relPhase
    ring
  unfold sineAmp
  simp_rw [E]
  rw [integral_div,integral_sub (pairAmp_L1 σ t) (pairAmp_L1 σ (-t))]
  change (pairAmp σ t-pairAmp σ (-t))/(2*Complex.I)=_
  rw [pairAmp_value,pairAmp_value]
  rw [show σ+(-t)/2=σ-t/2 by ring,show σ-(-t)/2=σ+t/2 by ring]
  push_cast
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

#print axioms pairAmp_value
#print axioms sineAmp_value
end AdS5CFT4.Perturbative.FluxTube
