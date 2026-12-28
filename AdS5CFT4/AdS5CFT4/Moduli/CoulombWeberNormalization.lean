import AdS5CFT4.Moduli.CoulombWeberCurrent
/-! Correct positive-frequency out normalization. The selected
DLMF 12.9.1 asymptotic and its differentiated leading term
are explicit input at +infinity on the pi/4 ray. Actual
Wronskian normalization follows from those limits and the
independently conserved oscillator current. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombWeber
open Real Complex Filter
open scoped Topology ComplexConjugate

def phaseAngle(v m2 t:ℝ):ℝ:=v*t^2/2+kappa v m2*Real.log (Real.sqrt (2*v)*t)+Real.pi/8
def phase(v m2 t:ℝ):ℂ:=Complex.exp (Complex.I*(phaseAngle v m2 t:ℂ))

theorem phase_unit(v m2 t:ℝ):conj (phase v m2 t)*phase v m2 t=1:=by
  have N:‖phase v m2 t‖=1:=by
    unfold phase
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [←Complex.normSq_eq_conj_mul_self,←Complex.sq_norm,N]
  norm_num

theorem normalization_amplitude {v t:ℝ}(vp:0<v)(tp:0<t)(m2:ℝ):
    normFactor v m2*(Real.exp (Real.pi*kappa v m2/4)/Real.sqrt (Real.sqrt (2*v)*t))=
      1/Real.sqrt (2*v*t):=by
  have p:0<Real.sqrt (2*v):=Real.sqrt_pos.mpr (by positivity)
  have S:Real.sqrt (Real.sqrt (2*v))*Real.sqrt (Real.sqrt (2*v)*t)=Real.sqrt (2*v*t):=by
    rw [←Real.sqrt_mul p.le]
    congr 1
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (by positivity)]
  unfold normFactor
  rw [div_mul_div_comm,←Real.exp_add,show -Real.pi*kappa v m2/4+Real.pi*kappa v m2/4=0 by ring,Real.exp_zero,S]

def scaledValue {v m2:ℝ}(F:Mode v m2)(t:ℝ):ℂ:=
  (Real.sqrt (2*v*t):ℂ)*phase v m2 t*F.Y t
def scaledDerivative {v m2:ℝ}(F:Mode v m2)(t:ℝ):ℂ:=
  (Real.sqrt (2/(v*t)):ℂ)*phase v m2 t*F.D t

theorem actual_scaled_product {v m2 t:ℝ}(vp:0<v)(tp:0<t)(F:Mode v m2):
    conj (scaledValue F t)*scaledDerivative F t=2*conj (F.Y t)*F.D t:=by
  have S:Real.sqrt (2*v*t)*Real.sqrt (2/(v*t))=2:=by
    rw [←Real.sqrt_mul (by positivity)]
    have E:2*v*t*(2/(v*t))=4:=by field_simp [vp.ne',tp.ne'] <;>ring
    rw [E]
    norm_num
  unfold scaledValue scaledDerivative
  simp only [map_mul,Complex.conj_ofReal]
  calc
    _=((Real.sqrt (2*v*t):ℂ)*(Real.sqrt (2/(v*t)):ℂ))*(conj (phase v m2 t)*phase v m2 t)*
      (conj (F.Y t)*F.D t):=by ring
    _=_:=by rw [←Complex.ofReal_mul,S,phase_unit,mul_one];norm_num;ring

structure PositiveFrequencyOut {v m2:ℝ}(F:Mode v m2):Prop where
  val: Tendsto (scaledValue F) atTop (𝓝 1)
  derivative: Tendsto (scaledDerivative F) atTop (𝓝 (-Complex.I))

theorem actual_normalized_current {v m2:ℝ}(vp:0<v)(F:Mode v m2)(H:PositiveFrequencyOut F)(t:ℝ):
    current F t=1:=by
  have C:Tendsto (fun t=>conj (scaledValue F t)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (Complex.continuous_conj.tendsto (1:ℂ)).comp H.val
  have P:Tendsto (fun t=>conj (scaledValue F t)*scaledDerivative F t) atTop (𝓝 (-Complex.I)):=by
    simpa using C.mul H.derivative
  have I:Tendsto (fun t=> -(conj (scaledValue F t)*scaledDerivative F t).im) atTop (𝓝 1):=by
    simpa using ((Complex.continuous_im.tendsto (-Complex.I)).comp P).neg
  have Y:Tendsto (current F) atTop (𝓝 1):=by
    apply I.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [actual_scaled_product vp hs]
    unfold current
    simp [Complex.mul_im,Complex.mul_re]
    ring
  have YC:Tendsto (current F) atTop (𝓝 (current F 0)):=
    (tendsto_const_nhds (x:=current F 0)).congr (fun s=>(actual_current_const F s).symm)
  rw [actual_current_const F t]
  exact tendsto_nhds_unique YC Y

#print axioms normalization_amplitude
#print axioms actual_scaled_product
#print axioms actual_normalized_current
end AdS5CFT4.Moduli.CoulombWeber
