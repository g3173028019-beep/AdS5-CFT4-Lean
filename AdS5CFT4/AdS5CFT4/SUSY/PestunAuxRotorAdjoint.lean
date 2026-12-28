import AdS5CFT4.SUSY.PestunAuxSpinRotor
/-! Actual conjugation of the literal gamma vector by
the real Spin(5) rotor. Matrix identities below ensure
transport of the full Γ^M auxiliary bilinear equations,
not merely the time-component Gram. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 sqNorm)

lemma axis_comm9(y:X4):axisGen y*gam 8=slash y:=by
 rw [axisGen,Matrix.mul_assoc,actual_gam_sq,mul_one]
lemma nine_axis(y:X4):gam 8*axisGen y= -slash y:=by
 rw [axisGen,←Matrix.mul_assoc,actual_slash_anti9,neg_mul,Matrix.mul_assoc,actual_gam_sq,mul_one]
lemma axis_gam9_axis(y:X4):axisGen y*gam 8*axisGen y=sqNorm y • gam 8:=by
 rw [axis_comm9,axisGen,←Matrix.mul_assoc,actual_slash_sq,smul_mul_assoc,one_mul]
lemma axis_gam(y:X4)(j:Fin 9)(H:j≠8):
 axisGen y*gam j=gam j*axisGen y-(2*component y j) • gam 8:=by
 have C:=eq_neg_of_add_eq_zero_left (actual_gam_anti 8 j H.symm)
 have D:slash y*gam j=(2*component y j) • (1:M)-gam j*slash y:=
  eq_sub_of_add_eq ((add_comm _ _).trans (actual_slash_anti y j))
 unfold axisGen
 calc
  _=slash y*(gam 8*gam j):=by rw [Matrix.mul_assoc]
  _= -(slash y*gam j)*gam 8:=by rw [C];noncomm_ring
  _=_:=by rw [D,neg_sub,sub_mul,smul_mul_assoc,one_mul,Matrix.mul_assoc]
lemma axis_gam_axis(y:X4)(j:Fin 9)(H:j≠8):
 axisGen y*gam j*axisGen y=(2*component y j) • slash y-sqNorm y • gam j:=by
 rw [axis_gam y j H,sub_mul,Matrix.mul_assoc,actual_axis_square,mul_smul_comm,mul_one,
  smul_mul_assoc,nine_axis,smul_neg,neg_smul]
 module
lemma actual_rotor_sandwich(y:X4)(c s:ℝ)(A:M):
 (rotor y c s)ᵀ*A*rotor y c s=
 c^2 • A+(c*s) • (axisGen y*A-A*axisGen y)-s^2 • (axisGen y*A*axisGen y):=by
 rw [actual_rotor_transpose];unfold rotor
 simp only [add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one]
 module
theorem actual_rotor_gamma9(y:X4)(c s:ℝ):
 (rotor y c s)ᵀ*gam 8*rotor y c s=(c^2-s^2*sqNorm y) • gam 8+(2*c*s) • slash y:=by
 rw [actual_rotor_sandwich,axis_gam9_axis,axis_comm9,nine_axis]
 module
theorem actual_rotor_gamma(y:X4)(c s:ℝ)(K:c^2+s^2*sqNorm y=1)(j:Fin 9)(H:j≠8):
 (rotor y c s)ᵀ*gam j*rotor y c s=
 gam j-(2*c*s*component y j) • gam 8-(2*s^2*component y j) • slash y:=by
 rw [actual_rotor_sandwich,axis_gam_axis y j H,axis_gam y j H]
 calc
  _=(c^2+s^2*sqNorm y) • gam j-(2*c*s*component y j) • gam 8-(2*s^2*component y j) • slash y:=by module
  _=_:=by rw [K,one_smul]
theorem actual_inverse_gamma9(y:X4)(c s:ℝ):
 rotor y c s*gam 8*(rotor y c s)ᵀ=(c^2-s^2*sqNorm y) • gam 8-(2*c*s) • slash y:=by
 have E:rotor y c (-s)=(rotor y c s)ᵀ:=by
  rw [actual_rotor_transpose];unfold rotor
  simp [neg_smul,sub_eq_add_neg]
 have F:=actual_rotor_gamma9 y c (-s)
 rw [E,Matrix.transpose_transpose] at F
 convert F using 1 <;>module
#print axioms actual_rotor_gamma9
#print axioms actual_rotor_gamma
#print axioms actual_inverse_gamma9
end AdS5CFT4.SUSY.PestunLocal
