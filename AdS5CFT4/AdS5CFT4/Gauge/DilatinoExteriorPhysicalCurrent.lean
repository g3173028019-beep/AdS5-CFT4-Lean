import AdS5CFT4.Gauge.DilatinoExteriorCurrent
/-! Literal Dirac current contractions of the original regular-frame
5d Clifford matrices, not a guessed symplectic form. The overall
minus sign is the future-directed probability-current convention. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoExterior
open Real Complex Matrix AdS5CFT4.SUSY.SchurKK
open RNDirac (gamma)
open DilatinoPole
open scoped BigOperators ComplexConjugate
def current(Γ:Mat)(ψ:Spin→ℂ):ℝ:=
  -(∑i:Spin,conj (ψ i)*(gamma 4*ᵥ(Γ*ᵥψ)) i).re
theorem radial_current_action(f e:ℝ)(p q:ℂ):
    gamma 4*ᵥ(Γr f*ᵥpolar (e:ℂ) p q)=polar (e:ℂ) (-(f:ℂ)*p) q:=by
  unfold Γr polar
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,
    radial_P,radial_M,time_P,time_M,smul_smul,smul_sub,smul_neg,neg_smul,smul_add,Matrix.mulVec_neg,sub_neg_eq_add]
  unfold a b
  push_cast
  module
theorem time_current_action(e:ℝ)(p q:ℂ):
    gamma 4*ᵥ(Γv*ᵥpolar (e:ℂ) p q)=polar (e:ℂ) (-2*p) 0:=by
  unfold Γv polar
  simp only [Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,radial_P,radial_M,time_P,time_M,
    smul_neg,neg_smul,smul_add,smul_smul,Matrix.mulVec_neg]
  module
theorem polar_read(f e:ℝ)(he:e^2=1)(p q:ℂ):
    current (Γr f) (polar (e:ℂ) p q)=4*(f*sq p-sq q):=by
  unfold current
  rw [radial_current_action]
  unfold polar seedP seedM eig sq
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination (2*f*p.re^2+2*f*p.im^2-2*q.re^2-2*q.im^2)*he
theorem time_read(e:ℝ)(he:e^2=1)(p q:ℂ):
    current Γv (polar (e:ℂ) p q)=8*sq p:=by
  unfold current
  rw [time_current_action]
  unfold polar seedP seedM eig sq
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination (4*p.re^2+4*p.im^2)*he
theorem current_real_smul(Γ:Mat)(ψ:Spin→ℂ)(z:ℝ):
    current Γ ((z:ℂ)•ψ)=z^2*current Γ ψ:=by
  unfold current
  simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]
  simp [Fintype.sum_sum_type,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring
theorem warp_amp {L r:ℝ}(hl:0<L)(hr:0<r):(r/L)^3*(amp L r)^2=1:=by
  unfold amp ThermalDilatino.outer
  rw [show (Real.sqrt (L/r)^3)^2=(Real.sqrt (L/r)^2)^3 by ring,sq_sqrt (by positivity)]
  field_simp [hl.ne',hr.ne']
theorem densitized_current{L r:ℝ}(hl:0<L)(hr:0<r)(f e:ℝ)(he:e^2=1)(p q:ℂ):
    (r/L)^3*current (Γr f) ((amp L r:ℂ)•polar (e:ℂ) p q)=4*(f*sq p-sq q) ∧
    (r/L)^3*current Γv ((amp L r:ℂ)•polar (e:ℂ) p q)=8*sq p:=by
  simp_rw [current_real_smul,polar_read f e he,time_read e he,←mul_assoc,warp_amp hl hr,one_mul]
  trivial
#print axioms polar_read
#print axioms time_read
#print axioms densitized_current
end AdS5CFT4.Gauge.DilatinoExterior
