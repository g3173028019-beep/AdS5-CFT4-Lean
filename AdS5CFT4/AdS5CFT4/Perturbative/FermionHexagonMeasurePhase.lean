import AdS5CFT4.Perturbative.FermionHexagonMeasureLimit

/-! Resolve the actual fermionic measure phase from the original
spin-frame normalization. Its positive magnitude and paired sign
are distinct from the scalar hexagon measure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep
open scoped ComplexConjugate

theorem invF_conj(g p:ℝ):invMinus g p=conj (invPlus g p):=by
  change (amplitude g p:ℂ)*phase (p/2)=conj ((amplitude g p:ℂ)*phase (-(p/2)))
  rw [map_mul,Complex.conj_ofReal,phase_components_real,phase_components_real,Real.cos_neg,Real.sin_neg]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,map_neg]
  ring

theorem fermion_inv_product(g p:ℝ):
    invMinus g p*invPlus g p=((amplitude g p)^2:ℝ):=by
  rw [invF_conj,Complex.conj_mul',invPlus_modulus]
  exact_mod_cast sq_abs (amplitude g p)

theorem fermion_same_factor(g p:ℝ):
    (1-(invMinus g p)^2)*(1-(invPlus g p)^2)=((‖1-(invPlus g p)^2‖)^2:ℝ):=by
  have E:1-(invMinus g p)^2=conj (1-(invPlus g p)^2):=by
    rw [invF_conj,map_sub,map_one,map_pow]
  rw [E,Complex.conj_mul']
  push_cast <;> rfl

def fermionMeasureAbs(g p:ℝ):ℝ:=(1+energy g p)/2*‖1-(invPlus g p)^2‖^2/(1-(amplitude g p)^2)

theorem actual_measure_phase(g p:ℝ)(G:0<g):
    fermionMeasure g p=I*phase (p/2)*(fermionMeasureAbs g p:ℂ):=by
  rw [actual_fermion_measure,fermion_inv_product]
  rw [show I*(g:ℂ)*fermionEta g p^2*(1-(invMinus g p)^2)*(1-(invPlus g p)^2)=
    I*(g:ℂ)*fermionEta g p^2*((1-(invMinus g p)^2)*(1-(invPlus g p)^2)) by ring,fermion_same_factor]
  have E:fermionEta g p^2=phase (p/2)*((1+energy g p)/(2*g):ℝ):=by
    unfold fermionEta
    rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (div_nonneg (by linarith [energy_pos g p]) (by positivity)),
      pow_two,←phase_add,show p/4+p/4=p/2 by ring]
  rw [E]
  unfold fermionMeasureAbs
  push_cast
  have N:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have U:1-(amplitude g p)^2≠0:=by
    have A:=amplitude_abs_lt_one g p
    nlinarith [sq_abs (amplitude g p),mul_pos (sub_pos.mpr A) (add_pos_of_pos_of_nonneg (by norm_num:0<(1:ℝ)) (abs_nonneg (amplitude g p)))]
  field_simp [N,Complex.ofReal_ne_zero.mpr U]
  <;> ring

theorem measure_abs_positive(g p:ℝ):0<fermionMeasureAbs g p:=by
  have A:=amplitude_abs_lt_one g p
  have D:0<1-(amplitude g p)^2:=by
    nlinarith [sq_abs (amplitude g p),mul_pos (sub_pos.mpr A) (add_pos_of_pos_of_nonneg (by norm_num:0<(1:ℝ)) (abs_nonneg (amplitude g p)))]
  have N:1-(invPlus g p)^2≠0:=by
    intro E
    have T:(invPlus g p)^2=1:=by linear_combination -E
    have H:=congrArg norm T
    rw [norm_pow,norm_one,invPlus_modulus,sq_abs] at H
    linarith
  unfold fermionMeasureAbs
  exact div_pos (mul_pos (div_pos (by linarith [energy_pos g p]) (by norm_num))
    (pow_pos (norm_pos_iff.mpr N) 2)) D

theorem actual_pair_measure_sign(g p:ℝ)(G:0<g):
    fermionMeasure g p*fermionMeasure g (-p)=
      -((fermionMeasureAbs g p*fermionMeasureAbs g (-p):ℝ):ℂ):=by
  rw [actual_measure_phase g p G,actual_measure_phase g (-p) G]
  have E:phase (p/2)*phase (-p/2)=1:=by rw [←phase_add,show p/2+ -p/2=0 by ring];simp [phase]
  push_cast
  rw [show I*phase (p/2)*(fermionMeasureAbs g p:ℂ)*(I*phase (-p/2)*(fermionMeasureAbs g (-p):ℂ))=
    I^2*(phase (p/2)*phase (-p/2))*((fermionMeasureAbs g p:ℂ)*(fermionMeasureAbs g (-p):ℂ)) by ring,
    Complex.I_sq,E]
  ring

#print axioms actual_measure_phase
#print axioms measure_abs_positive
#print axioms actual_pair_measure_sign
end AdS5CFT4.Perturbative.BetheFiniteG
