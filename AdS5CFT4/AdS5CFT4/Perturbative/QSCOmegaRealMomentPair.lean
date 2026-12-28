import AdS5CFT4.Perturbative.QSCOmegaNormalizedRealCut

/-! For the standard real Konishi Laurent slice the physical pair
of noninteger asymptotic moments consists of two real scalars
with opposite known unit phases. Unit Pf thus imposes an actual
real positive product, rather than two unrelated complex equations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def kinHalfPhase(d:ℝ):ℂ:=physPhase ((d:ℂ)/2)

theorem kin_half_phase_ne(d:ℝ):kinHalfPhase d≠0:=physPhase_ne _

theorem kin_half_phase_conj(d:ℝ):conj (kinHalfPhase d)=(kinHalfPhase d)⁻¹:=by
  apply phase_conj_inv
  simp [div_eq_mul_inv,conj_two_actual]

theorem kin_half_phase_square(d:ℝ):(kinHalfPhase d)^2=(kinPhase d)⁻¹:=by
  unfold kinHalfPhase physPhase kinPhase Omega.phase
  rw [pow_two,←Complex.exp_add,←Complex.exp_neg]
  congr 1
  ring

theorem paired_flip_01(d:ℝ):pairedColumnFlip d 0*pairedColumnFlip d 1= -(kinHalfPhase d)^2:=by
  change (1*colFlip d 0)*(1*colFlip d 1)=_
  rw [one_mul,one_mul,colFlip_product]
  have E:kinH d 0+kinH d 1=(d:ℂ)+1:=by simp [kinH];ring
  rw [E]
  unfold kinHalfPhase physPhase
  rw [pow_two,←Complex.exp_add,show (Real.pi:ℂ)*I*((d:ℂ)+1)=
    ((Real.pi:ℂ)*I*((d:ℂ)/2)+(Real.pi:ℂ)*I*((d:ℂ)/2))+(Real.pi:ℂ)*I by ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem paired_flip_23(d:ℝ):pairedColumnFlip d 2*pairedColumnFlip d 3= -((kinHalfPhase d)⁻¹)^2:=by
  change ((-1)*colFlip d 2)*((-1)*colFlip d 3)=_
  rw [neg_one_mul,neg_one_mul,neg_mul_neg,colFlip_product]
  have E:kinH d 2+kinH d 3= -(d:ℂ)+1:=by simp [kinH];ring
  rw [E]
  unfold kinHalfPhase physPhase
  rw [←Complex.exp_neg,pow_two,←Complex.exp_add,show (Real.pi:ℂ)*I*(-(d:ℂ)+1)=
    (-((Real.pi:ℂ)*I*((d:ℂ)/2))+ -((Real.pi:ℂ)*I*((d:ℂ)/2)))+(Real.pi:ℂ)*I by ring,
    Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]

theorem phase_real_amplitude(z p:ℂ)(P:p≠0)(C:conj p=p⁻¹)(Z:z=p^2*conj z):
    ∃r:ℝ,z=p*(r:ℂ):=by
  let w:=z/p
  have A:conj w=w:=by
    unfold w
    simp only [map_div₀,C]
    apply (eq_div_iff P).mpr
    rw [div_eq_mul_inv,inv_inv]
    linear_combination -Z
  have B:(w.re:ℂ)=w:=by
    apply Complex.ext
    · simp
    · have J:=congrArg Complex.im A
      simp at J
      simp
      linarith
  exact ⟨w.re,by rw [B];exact (div_mul_cancel₀ z P).symm.trans (mul_comm _ _)⟩

theorem normalized_real_pair_amplitudes(g d:ℝ)(G:0<g)(f:Fin 4→ℂ→ℂ)(T:NormalizedPhysicalTrial g d f)
    (R:LaurentReality kinRealitySign f)
    (M:∀z,0<z.im→T.mixed.Q (upperFlip z)=
      diagonal (rowFlip kinRealitySign)*conjMat (T.mixed.Q z)*diagonal (pairedColumnFlip d)):
    let J:=Omega.momentMatrix g (analyticCutQRaw g f T.mixed.Q false)
      (analyticCutQRaw g f T.mixed.Q true)
    ∃a b:ℝ,J 0 1=kinHalfPhase d*(a:ℂ)∧J 2 3=(kinHalfPhase d)⁻¹*(b:ℂ):=by
  let J:=Omega.momentMatrix g (analyticCutQRaw g f T.mixed.Q false)
    (analyticCutQRaw g f T.mixed.Q true)
  have A:=normalized_real_moment g d G f T R M 0 1
  have B:=normalized_real_moment g d G f T R M 2 3
  change J 0 1= -pairedColumnFlip d 0*pairedColumnFlip d 1*conj (J 0 1) at A
  change J 2 3= -pairedColumnFlip d 2*pairedColumnFlip d 3*conj (J 2 3) at B
  rw [neg_mul,paired_flip_01,neg_neg] at A
  rw [neg_mul,paired_flip_23,neg_neg] at B
  obtain ⟨a,U⟩:=phase_real_amplitude _ _ (kin_half_phase_ne d) (kin_half_phase_conj d) A
  obtain ⟨b,V⟩:=phase_real_amplitude _ _ (inv_ne_zero (kin_half_phase_ne d))
    (by rw [map_inv₀,kin_half_phase_conj]) B
  exact ⟨a,b,U,V⟩

theorem real_pair_unit_pf(d:ℝ)(D:∀n:ℤ,d≠n)(J:Mat4)(S:kinPhaseSupport J)(a b:ℝ)
    (A:J 0 1=kinHalfPhase d*(a:ℂ))(B:J 2 3=(kinHalfPhase d)⁻¹*(b:ℂ)):
    omegaPf (kinPhaseMode d J+J)=1↔a*b=(Real.sin (Real.pi*d/2))^2:=by
  rw [kin_phase_unit_pf d D J S,A,B]
  have E:(kinHalfPhase d*(a:ℂ))*((kinHalfPhase d)⁻¹*(b:ℂ))=(a:ℂ)*(b:ℂ):=by
    calc
      _=(kinHalfPhase d*(kinHalfPhase d)⁻¹)*((a:ℂ)*(b:ℂ)):=by ring
      _=_:=by rw [mul_inv_cancel₀ (kin_half_phase_ne d),one_mul]
  have K:Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2)=((Real.sin (Real.pi*d/2)):ℂ):=by push_cast; rfl
  rw [E,K,←Complex.ofReal_mul,←Complex.ofReal_pow,Complex.ofReal_inj]

theorem real_pair_pf_product_pos(d:ℝ)(D:∀n:ℤ,d≠n)(a b:ℝ)
    (P:a*b=(Real.sin (Real.pi*d/2))^2):0<a*b:=by
  rw [P]
  apply sq_pos_of_ne_zero
  intro Z
  have Q:Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2)=0:=by
    exact_mod_cast Z
  have H:=kin_phase_pair_product d
  rw [Q,zero_pow (by decide :2≠0),mul_zero] at H
  obtain ⟨N,M,_⟩:=kin_phase_noninteger d D
  exact (mul_ne_zero (sub_ne_zero.mpr N.symm) (sub_ne_zero.mpr M.symm)) H

#print axioms normalized_real_pair_amplitudes
#print axioms real_pair_unit_pf
#print axioms real_pair_pf_product_pos
end AdS5CFT4.Perturbative.QSC.MixedQ
