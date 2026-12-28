import AdS5CFT4.Perturbative.QSCKonishiRealSeeds
import AdS5CFT4.Perturbative.QSCKonishiCanonicalMixed

/-! The actual principal-power phase under upper-half
plane reflection u↦−conj(u). This map stays in the
same regular upper half-plane. It is not the map u↦−u
across a branch cut. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def upperFlip(z:ℂ):ℂ:= -conj z

@[simp] theorem upperFlip_im(z:ℂ):(upperFlip z).im=z.im:=by simp [upperFlip]
@[simp] theorem upperFlip_norm(z:ℂ):‖upperFlip z‖=‖z‖:=by simp [upperFlip]
@[simp] theorem upperFlip_invol(z:ℂ):upperFlip (upperFlip z)=z:=by simp [upperFlip]
theorem upperFlip_ne(z:ℂ)(Z:z≠0):upperFlip z≠0:=by simp [upperFlip,Z]
theorem upperFlip_inv(z:ℂ):upperFlip z⁻¹=(upperFlip z)⁻¹:=by simp [upperFlip]
theorem upperFlip_rising(z:ℂ)(n:ℕ):upperFlip (rising z n)=rising (upperFlip z) n:=by
  unfold upperFlip rising
  simp [map_add,map_mul]
  ring
theorem upperFlip_half(z:ℂ):upperFlip (z+I/2)=upperFlip z+I/2:=by
  unfold upperFlip
  simp [map_add,div_eq_mul_inv,conj_two_actual]
  ring

theorem upperFlip_log(z:ℂ)(Z:0<z.im):
    log (upperFlip z)=conj (log z)+(Real.pi:ℂ)*I:=by
  have A:z.arg≠Real.pi:=by
    intro H
    have J:=(arg_eq_pi_iff.mp H).2
    linarith
  have B:(conj z).im<0:=by simp;assumption
  apply Complex.ext
  · rw [log_re,upperFlip_norm]
    simp [log_re,Complex.mul_re]
  · unfold upperFlip
    rw [log_im,arg_neg_eq_arg_add_pi_of_im_neg B,arg_conj,if_neg A]
    simp [log_im,Complex.add_im,Complex.mul_im]

def physPhase(e:ℂ):ℂ:=exp ((Real.pi:ℂ)*I*e)

theorem upperFlip_cpow(z e:ℂ)(Z:0<z.im)(R:conj e=e):
    (upperFlip z)^e=physPhase e*conj (z^e):=by
  rw [cpow_def_of_ne_zero (upperFlip_ne z (upper_nonzero z Z)),cpow_def_of_ne_zero (upper_nonzero z Z)]
  rw [upperFlip_log z Z,←Complex.exp_conj,map_mul,R]
  unfold physPhase
  rw [show (conj (log z)+(Real.pi:ℂ)*I)*e=(Real.pi:ℂ)*I*e+conj (log z)*e by ring,Complex.exp_add]

def mParity:Vec4:=![1,-1,1,-1]

theorem mParity_phase(a:Fin 4):physPhase (-kinM a)=mParity a:=by
  fin_cases a
  · change exp ((Real.pi:ℂ)*I*(-2))=1
    rw [show (Real.pi:ℂ)*I*(-2)= -((Real.pi:ℂ)*I+(Real.pi:ℂ)*I) by ring,
      Complex.exp_neg,Complex.exp_add,Complex.exp_pi_mul_I]
    norm_num
  · change exp ((Real.pi:ℂ)*I*(-1))= -1
    rw [show (Real.pi:ℂ)*I*(-1)= -((Real.pi:ℂ)*I) by ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  · change exp ((Real.pi:ℂ)*I*(-0))=1
    simp
  · change exp ((Real.pi:ℂ)*I*(-(-1)))= -1
    simp [Complex.exp_pi_mul_I]

theorem phase_sub_charge(d:ℝ)(i a:Fin 4):physPhase (kinH d i-kinM a)=physPhase (kinH d i)*mParity a:=by
  rw [←mParity_phase]
  unfold physPhase
  rw [show (Real.pi:ℂ)*I*(kinH d i-kinM a)=(Real.pi:ℂ)*I*kinH d i+(Real.pi:ℂ)*I*(-kinM a) by ring,Complex.exp_add]

#print axioms upperFlip_log
#print axioms upperFlip_cpow
#print axioms phase_sub_charge
end AdS5CFT4.Perturbative.QSC.MixedQ
