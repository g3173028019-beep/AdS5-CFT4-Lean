import AdS5CFT4.Perturbative.QSCKonishiOmegaPhase

/-! Real physical noninteger Konishi dimensions: the measured
asymptotic monodromy can only couple 01 and 23 among the five
left-right skew constant modes; all mixed-sign charge moments and
modes vanish. Explicit formula retains the correct phase sign. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

theorem omega_phase_cross_zero(h:Vec4)(J W:Mat4)(H:Omega.phaseCondition h J W)
    (S:Jᵀ= -J)(T:Wᵀ= -W)(i j:Fin 4)(N:Omega.phase (h i)≠Omega.phase (h j)):
    J i j=0∧W i j=0:=by
  have A:=H i j
  have B:=H j i
  have JJ:J j i= -J i j:=congrArg (fun M:Mat4=>M i j) S
  have WW:W j i= -W i j:=congrArg (fun M:Mat4=>M i j) T
  rw [JJ,WW] at B
  have E:(W i j-J i j)*(Omega.phase (h i)-Omega.phase (h j))=0:=by
    linear_combination B+A
  have L:W i j-J i j=0:=(mul_eq_zero.mp E).resolve_right (sub_ne_zero.mpr N)
  rw [L,zero_mul] at A
  constructor
  · linear_combination A/2-L/2
  · linear_combination A/2+L/2

def kinPhaseMode(d:ℝ)(J:Mat4):Mat4:=
  omegaMode ![-J 0 1*(1+kinPhase d)/(1-kinPhase d),0,0,0,
    -J 2 3*(1+(kinPhase d)⁻¹)/(1-(kinPhase d)⁻¹)]

def kinPhaseSupport(J:Mat4):Prop:=
  Jᵀ= -J∧J 0 2=0∧J 0 3=0∧J 1 2=0∧J 1 3=0

theorem kin_phase_mode_read(d:ℝ)(J W:Mat4)(D:∀n:ℤ,d≠n)(S:Jᵀ= -J)(T:omegaLeftRight W):
    Omega.phaseCondition (kinH d) J W↔kinPhaseSupport J∧W=kinPhaseMode d J:=by
  obtain ⟨N,P,K⟩:=kin_phase_noninteger d D
  have E(i:Fin 4):Omega.phase (kinH d i)=
      (![kinPhase d,kinPhase d,(kinPhase d)⁻¹,(kinPhase d)⁻¹]:Vec4) i:=
    congrFun (kin_phase_read d) i
  constructor
  · intro H
    have A:∀i j:Fin 4,i.val<2→2≤j.val→J i j=0∧W i j=0:=by
      intro i j I L
      apply omega_phase_cross_zero _ J W H S T.1
      rw [E i,E j]
      fin_cases i <;>fin_cases j <;>simp_all
    have A02:=A 0 2 (by decide) (by decide)
    have A03:=A 0 3 (by decide) (by decide)
    have A12:=A 1 2 (by decide) (by decide)
    have A13:=A 1 3 (by decide) (by decide)
    refine ⟨⟨S,A02.1,A03.1,A12.1,A13.1⟩,?_⟩
    have B:=H 0 1
    have C:=H 2 3
    rw [E 1] at B
    rw [E 3] at C
    have B0:W 0 1= -J 0 1*(1+kinPhase d)/(1-kinPhase d):=by
      apply (eq_div_iff (sub_ne_zero.mpr N.symm)).mpr
      change W 0 1+J 0 1=(W 0 1-J 0 1)*kinPhase d at B
      linear_combination B
    have C0:W 2 3= -J 2 3*(1+(kinPhase d)⁻¹)/(1-(kinPhase d)⁻¹):=by
      apply (eq_div_iff (sub_ne_zero.mpr P.symm)).mpr
      change W 2 3+J 2 3=(W 2 3-J 2 3)*(kinPhase d)⁻¹ at C
      linear_combination C
    rw [←omega_mode_coordinates W T,B0,A02.2,A03.2,A13.2,C0]
    rfl
  · rintro ⟨J0,rfl⟩
    have D0(i:Fin 4):J i i=0:=by
      have Z:=congrArg (fun M:Mat4=>M i i) S
      change J i i= -J i i at Z
      linear_combination Z/2
    have JS(i j:Fin 4):J j i= -J i j:=congrArg (fun M:Mat4=>M i j) S
    have F01: -J 0 1*(1+kinPhase d)/(1-kinPhase d)+J 0 1=
        (-J 0 1*(1+kinPhase d)/(1-kinPhase d)-J 0 1)*kinPhase d:=by
      field_simp [sub_ne_zero.mpr N.symm] <;>ring
    have F23: -J 2 3*(1+(kinPhase d)⁻¹)/(1-(kinPhase d)⁻¹)+J 2 3=
        (-J 2 3*(1+(kinPhase d)⁻¹)/(1-(kinPhase d)⁻¹)-J 2 3)*(kinPhase d)⁻¹:=by
      field_simp [sub_ne_zero.mpr P.symm] <;>ring
    obtain ⟨_,J02,J03,J12,J13⟩:=J0
    intro i j
    rw [E j]
    fin_cases i <;>fin_cases j <;>
      simp [kinPhaseMode,omegaMode,AdS5CFT4.Perturbative.QSC.matrix,D0,JS 0 1,JS 0 2,
        JS 0 3,JS 1 2,JS 1 3,JS 2 3,J02,J03,J12,J13] <;>
      first | exact F01 | exact F23 | (field_simp [sub_ne_zero.mpr N.symm,sub_ne_zero.mpr P.symm] <;>ring)

theorem kin_phase_even_mode(n:ℤ)(J W:Mat4):
    Omega.phaseCondition (kinH (2*(n:ℝ))) J W↔J=0:=by
  have P(i:Fin 4):Omega.phase (kinH (2*(n:ℝ)) i)=1:=by
    have H:=congrFun (kin_phase_read (2*(n:ℝ))) i
    rw [kin_phase_even] at H
    fin_cases i <;>simpa using H
  constructor
  · intro H
    ext i j
    exact Omega.phase_resonance _ _ _ (H i j) (P j)
  · rintro rfl i j
    rw [P j]
    simp

theorem kin_phase_odd_mode(n:ℤ)(J W:Mat4):
    Omega.phaseCondition (kinH (2*(n:ℝ)+1)) J W↔W=0:=by
  have P(i:Fin 4):Omega.phase (kinH (2*(n:ℝ)+1) i)= -1:=by
    have H:=congrFun (kin_phase_read (2*(n:ℝ)+1)) i
    rw [kin_phase_odd] at H
    fin_cases i <;>simpa using H
  constructor
  · intro H
    ext i j
    have E:=H i j
    rw [P j] at E
    change W i j=0
    linear_combination E/2
  · rintro rfl i j
    rw [P j]
    simp

#print axioms kin_phase_mode_read
#print axioms kin_phase_even_mode
#print axioms kin_phase_odd_mode
end AdS5CFT4.Perturbative.QSC.MixedQ
