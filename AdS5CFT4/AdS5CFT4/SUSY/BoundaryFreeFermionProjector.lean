import AdS5CFT4.SUSY.BoundaryFreeSpinImage
import AdS5CFT4.SUSY.DGRTCount
/-! The selected boundary kernel of the original positive MW
spinor has the actual two commuting Clifford projections.
In Euclidean continuation use complex chiral 16; final
Majorana Wick factor is extra physical input from the original
Lorentzian real action. The trace is independently read, not
guessed from the number of scalar fields. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin ClassicalSYM EuInstanton NSBoundary
def chiP(s:ℂ):M32:=(1/2:ℂ) • (1+s • chirality)
def gateP:M32:=(1/2:ℂ) • (1+Janus.B2)
def fermP(s:ℂ):M32:=chiP s*gateP
lemma chi_gamma_anti(i:Fin 4):chirality*euGamma i= -(euGamma i*chirality):=by
 unfold euGamma EΓ
 rw [mul_smul_comm,chirality_anti10,smul_neg,smul_mul_assoc]
lemma chi_proj_square(s:ℂ)(h:s*s=1):chiP s*chiP s=chiP s:=by
 unfold chiP
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,add_mul,mul_one,one_mul,smul_add,DGRT.C_sq,h,one_smul]
 calc
  _=((1+s*s)/4:ℂ) • (1:M32)+(s/2:ℂ) • chirality:=by module
  _=_:=by rw [h];module
lemma gate_proj_square:gateP*gateP=gateP:=by
 unfold gateP
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,add_mul,mul_one,one_mul,smul_add,Janus.B2sq]
 module
lemma projector_comm(s:ℂ):chiP s*gateP=gateP*chiP s:=by
 unfold chiP gateP
 simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_one,one_mul,smul_smul,smul_add]
 rw [show chirality*Janus.B2=Janus.B2*chirality from Janus.even_B2]
 module
lemma ferm_proj_square(s:ℂ)(h:s*s=1):fermP s*fermP s=fermP s:=by
 unfold fermP
 calc
  _=chiP s*(gateP*chiP s)*gateP:=by noncomm_ring
  _=chiP s*(chiP s*gateP)*gateP:=by rw [←projector_comm s]
  _=(chiP s*chiP s)*(gateP*gateP):=by noncomm_ring
  _=_:=by rw [chi_proj_square s h,gate_proj_square]
lemma gamma_chi_flip(i:Fin 4)(s:ℂ):euGamma i*chiP s=chiP (-s)*euGamma i:=by
 have H:euGamma i*chirality= -(chirality*euGamma i):=by rw [chi_gamma_anti,neg_neg]
 unfold chiP
 simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,H,smul_neg,neg_smul,neg_mul]
lemma gamma_gate_comm(i:Fin 4)(h:i≠3):euGamma i*gateP=gateP*euGamma i:=by
 have E:Janus.B2*euGamma i=euGamma i*Janus.B2:=by rw [gate_gamma_eu,spaceSign,if_neg h,one_smul]
 unfold gateP
 rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,E]
lemma gamma_ferm_flip(i:Fin 4)(h:i≠3)(s:ℂ):
 euGamma i*fermP s=fermP (-s)*euGamma i:=by
 unfold fermP
 rw [←mul_assoc,gamma_chi_flip,mul_assoc,gamma_gate_comm i h,←mul_assoc]
lemma ferm_trace_gate:Matrix.trace Janus.B2=0:=by
 apply DGRT.trace_anti (euGamma_sq 3)
 rw [gate_gamma_eu,spaceSign,if_pos rfl,neg_one_smul,neg_neg]
lemma ferm_trace_mixed:Matrix.trace (chirality*Janus.B2)=0:=by
 apply DGRT.trace_anti (euGamma_sq 0)
 have E:euGamma 0*chirality= -(chirality*euGamma 0):=by rw [chi_gamma_anti,neg_neg]
 have F:Janus.B2*euGamma 0=euGamma 0*Janus.B2:=by
  rw [gate_gamma_eu,spaceSign,if_neg (by decide),one_smul]
 rw [←mul_assoc,E,neg_mul,mul_assoc,←F,←mul_assoc]
theorem actual_ferm_trace(s:ℂ):Matrix.trace (fermP s)=8:=by
 unfold fermP chiP gateP
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,mul_one,one_mul,Matrix.trace_smul,Matrix.trace_add,
  ferm_trace_gate,ferm_trace_mixed,DGRT.trace_C,smul_eq_mul,mul_zero,add_zero,Matrix.trace_one]
 norm_num [S32,S16,SchurKK.Spin]
#print axioms ferm_proj_square
#print axioms gamma_ferm_flip
#print axioms actual_ferm_trace
end AdS5CFT4.SUSY.BoundaryFree
