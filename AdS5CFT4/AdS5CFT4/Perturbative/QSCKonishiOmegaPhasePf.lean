import AdS5CFT4.Perturbative.QSCKonishiOmegaPhaseModes

/-! The actual noninteger charge-selected ω asymptotic Pfaffian
is exactly one scalar equation for two measured cut moments:
J01 J23 = sin²(πΔ/2). This follows independently from true
coth asymptotics and monodromy phase rather than assuming the
usual moment quantization formula as a definition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

theorem kin_phase_pair_product(d:ℝ):
    (1-kinPhase d)*(1-(kinPhase d)⁻¹)=4*(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2:=by
  let θ:ℂ:=(Real.pi:ℂ)*(d:ℂ)/2
  let a:=Complex.exp (θ*I)
  let b:=Complex.exp (-θ*I)
  have H:a*b=1:=by
    unfold a b
    rw [←Complex.exp_add,show θ*I+ -θ*I=0 by ring,Complex.exp_zero]
  have P:kinPhase d=b^2:=by
    unfold kinPhase Omega.phase b θ
    rw [pow_two,←Complex.exp_add]
    congr 1
    ring
  have Q:(kinPhase d)⁻¹=a^2:=by
    apply inv_eq_of_mul_eq_one_left
    rw [P,←mul_pow,H,one_pow]
  rw [Q,P]
  change (1-b^2)*(1-a^2)=4*(((b-a)*I/2))^2
  calc
    _= -(b-a)^2+(a*b-1)^2:=by ring
    _= -(b-a)^2:=by rw [H,sub_self,zero_pow (by decide :2≠0),add_zero]
    _= _:=by rw [div_pow,mul_pow,I_sq];ring

private theorem shifted_phase_plus(p J:ℂ)(P:p≠1):
    -J*(1+p)/(1-p)+J= -2*p*J/(1-p):=by
  apply (eq_div_iff (sub_ne_zero.mpr P.symm)).mpr
  rw [add_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr P.symm)]
  ring

theorem kin_phase_pf_read(d:ℝ)(D:∀n:ℤ,d≠n)(J:Mat4)(S:kinPhaseSupport J):
    omegaPf (kinPhaseMode d J+J)=
      J 0 1*J 2 3/(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2:=by
  obtain ⟨P,R,_⟩:=kin_phase_noninteger d D
  obtain ⟨_,J02,J03,J12,J13⟩:=S
  have N:kinPhase d≠0:=kin_phase_ne_zero d
  let p:=kinPhase d
  have A: -J 0 1*(1+p)/(1-p)+J 0 1= -2*p*J 0 1/(1-p):=shifted_phase_plus p (J 0 1) P
  have B: -J 2 3*(1+p⁻¹)/(1-p⁻¹)+J 2 3= -2*p⁻¹*J 2 3/(1-p⁻¹):=shifted_phase_plus (p⁻¹) (J 2 3) R
  have C: (1-p)*(1-p⁻¹)=4*(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2:=kin_phase_pair_product d
  have NC:(1-p)*(1-p⁻¹)≠0:=mul_ne_zero (sub_ne_zero.mpr P.symm) (sub_ne_zero.mpr R.symm)
  have SN:(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2≠0:=by
    intro E;rw [C,E,mul_zero] at NC;exact NC rfl
  unfold omegaPf
  change (-J 0 1*(1+p)/(1-p)+J 0 1)*(-J 2 3*(1+p⁻¹)/(1-p⁻¹)+J 2 3)-
    (0+J 0 2)*(0+J 1 3)+(0+J 0 3)*(0+J 1 2)=_
  rw [J02,J03,J12,J13,A,B]
  simp only [add_zero,mul_zero,sub_zero,zero_mul]
  calc
    _=4*(p*p⁻¹)*(J 0 1*J 2 3)/((1-p)*(1-p⁻¹)):=by rw [div_mul_div_comm];congr 1;ring
    _=_:=by rw [mul_inv_cancel₀ N,mul_one,C];field_simp [SN]

theorem kin_phase_unit_pf(d:ℝ)(D:∀n:ℤ,d≠n)(J:Mat4)(S:kinPhaseSupport J):
    omegaPf (kinPhaseMode d J+J)=1↔
      J 0 1*J 2 3=(Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2:=by
  obtain ⟨P,R,_⟩:=kin_phase_noninteger d D
  have N: (1-kinPhase d)*(1-(kinPhase d)⁻¹)≠0:=
    mul_ne_zero (sub_ne_zero.mpr P.symm) (sub_ne_zero.mpr R.symm)
  rw [kin_phase_pair_product] at N
  have SN: (Complex.sin ((Real.pi:ℂ)*(d:ℂ)/2))^2≠0:=(mul_ne_zero_iff.mp N).2
  rw [kin_phase_pf_read d D J S,div_eq_iff SN,one_mul]

#print axioms kin_phase_pair_product
#print axioms kin_phase_pf_read
#print axioms kin_phase_unit_pf
end AdS5CFT4.Perturbative.QSC.MixedQ
