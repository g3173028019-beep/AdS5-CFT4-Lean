import AdS5CFT4.Perturbative.QSCOmegaPhysicalFit

/-! Physical L=S=2 Konishi charge phases in the original Qω
asymptotic monodromy. Noninteger, odd integer and even integer
dimensions are genuinely different. No division at resonant phases. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set
set_option backward.isDefEq.respectTransparency false

def kinPhase(d:ℝ):ℂ:=Omega.phase ((d:ℂ)/2)

theorem omega_phase_add(h k:ℂ):Omega.phase (h+k)=Omega.phase h*Omega.phase k:=by
  unfold Omega.phase
  rw [←Complex.exp_add]
  congr 1
  ring

theorem omega_phase_int(n:ℤ):Omega.phase (n:ℂ)=1:=by
  unfold Omega.phase
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨-n,?_⟩
  push_cast
  ring

theorem omega_phase_neg(h:ℂ):Omega.phase (-h)=(Omega.phase h)⁻¹:=by
  unfold Omega.phase
  rw [←Complex.exp_neg]
  congr 1
  ring

theorem kin_phase_ne_zero(d:ℝ):kinPhase d≠0:=Complex.exp_ne_zero _

theorem kin_phase_read(d:ℝ): (fun i=>Omega.phase (kinH d i))=
    ![kinPhase d,kinPhase d,(kinPhase d)⁻¹,(kinPhase d)⁻¹]:=by
  funext i
  fin_cases i
  · rfl
  · change Omega.phase ((d:ℂ)/2+1)=kinPhase d
    rw [omega_phase_add,show Omega.phase 1=1 from by simpa only [Int.cast_one] using omega_phase_int 1,mul_one]
    rfl
  · change Omega.phase (-(d:ℂ)/2)=(kinPhase d)⁻¹
    rw [neg_div,omega_phase_neg]
    rfl
  · change Omega.phase (1-(d:ℂ)/2)=(kinPhase d)⁻¹
    rw [sub_eq_add_neg,omega_phase_add,show Omega.phase 1=1 from by simpa only [Int.cast_one] using omega_phase_int 1,
      one_mul,omega_phase_neg]
    rfl

theorem kin_phase_noninteger(d:ℝ)(D:∀n:ℤ,d≠n):
    kinPhase d≠1∧(kinPhase d)⁻¹≠1∧kinPhase d≠(kinPhase d)⁻¹:=by
  have A:kinPhase d≠(kinPhase d)⁻¹:=by
    intro E
    rw [kinPhase,←omega_phase_neg] at E
    obtain ⟨n,H⟩:=Omega.phase_difference_integer _ _ E
    have F:=congrArg Complex.re H
    simp [Complex.sub_re,Complex.div_re,Complex.neg_re] at F
    apply D n
    linarith
  have B:kinPhase d≠1:=by
    intro E
    exact A (by rw [E,inv_one])
  exact ⟨B,fun E=>B (inv_eq_one.mp E),A⟩

theorem kin_phase_even(n:ℤ):kinPhase (2*(n:ℝ))=1:=by
  unfold kinPhase
  rw [show ((2*(n:ℝ):ℝ):ℂ)/2=(n:ℂ) by push_cast;ring]
  exact omega_phase_int n

theorem kin_phase_odd(n:ℤ):kinPhase (2*(n:ℝ)+1)= -1:=by
  unfold kinPhase
  rw [show ((2*(n:ℝ)+1:ℝ):ℂ)/2=(n:ℂ)+1/2 by push_cast;ring,
    omega_phase_add,omega_phase_int,one_mul]
  unfold Omega.phase
  rw [show -2*I*(Real.pi:ℂ)*(1/2)= -(Real.pi:ℂ)*I by ring,
    neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  norm_num

#print axioms kin_phase_read
#print axioms kin_phase_noninteger
#print axioms kin_phase_even
#print axioms kin_phase_odd
end AdS5CFT4.Perturbative.QSC.MixedQ
