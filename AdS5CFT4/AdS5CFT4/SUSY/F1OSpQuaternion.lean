import AdS5CFT4.SUSY.SchurF1KappaFixed
import AdS5CFT4.SUSY.RankWallOSpTheta
/-! Straight F1 gives two quaternionic factors (not the two real
factors of the rank-wall OSp(4|4)). Derive both from the actual
ten-dimensional Majorana matrix and normalized κ. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK RankWall
def JA:M:=(-Complex.I) • ga 2
def JS:M:=τ 1*τ 3*τ 4

lemma JAfactor:(gLower 0*rGamma)*(ga 0*ga 2*ga 4)=ga 2:=by
 have h0:gLower 0= -(ga 0):=by simp [gLower,η]
 have h2:ga 2*ga 2=1:=by simpa [ga,scaleA] using gamma_square (2:Fin 5)
 have h4:ga 4*ga 4=1:=by simpa [ga,scaleA] using gamma_square (4:Fin 5)
 have h00:ga 0*ga 0= -(1:M):=by rw [ga,scaleA,if_pos rfl,smul_mul_assoc,mul_smul_comm,smul_smul,gamma_square];simp [Complex.I_mul_I,neg_smul]
 rw [h0,rGamma,rid]
 calc
  _= -(ga 0*(ga 4*ga 0)*ga 2*ga 4):=by noncomm_ring
  _=ga 0*(ga 0*ga 4)*ga 2*ga 4:=by rw [ga_anti_wall 4 0 (by decide),mul_neg,neg_mul,neg_mul,neg_neg]
  _= -(ga 4*ga 2*ga 4):=by rw [←mul_assoc (ga 0) (ga 0) (ga 4),h00]; simp [neg_mul]
  _=ga 2:=by rw [ga_anti_wall 4 2 (by decide),neg_mul,neg_neg,mul_assoc,h4,mul_one]

lemma f1_factor_matrix:f1J*bLeft=JS ⊗ₖ JA:=by
 unfold f1J bLeft JS JA aK sK
 simp only [mul_smul_comm,smul_mul_assoc,←Matrix.mul_kronecker_mul,one_mul,mul_one]
 rw [JAfactor,Matrix.kronecker_smul,←mul_assoc (τ 1) (τ 3) (τ 4)]

theorem f1_quaternion(v:V16):f1Q v=(JS ⊗ₖ JA) *ᵥ conjV v:=by
 rw [f1Q,majorana16_block,Matrix.mulVec_mulVec,f1_factor_matrix]

lemma JSsimplify:JS= -(Γ 2*Γ 4*Γ 0):=by
 unfold JS
 rw [show τ 1*τ 3=Γ 2*Γ 4 from τ_pair (1:Fin 4) (3:Fin 4),show τ 4= -Γ 0 from τ_last,mul_neg]

lemma JA_skew:JAᵀ= -JA:=by
 ext a b;rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [JA,ga,scaleA,Γ,off,sig,pauli,Matrix.fromBlocks,Complex.I_mul_I]
lemma JA_real:mbar JA=JA:=by
 ext a b;rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [mbar,JA,ga,scaleA,Γ,off,sig,pauli,Matrix.fromBlocks,Complex.I_mul_I,Complex.star_def]
lemma JA_sq:JA*JA= -1:=by
 unfold JA
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,show ga 2=Γ 2 by simp [ga,scaleA],gamma_square]
 simp [Complex.I_mul_I,neg_smul]
lemma JS_skew:JSᵀ= -JS:=by
 rw [JSsimplify]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [Γ,radial,off,fourth,sig,pauli,Matrix.fromBlocks,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Complex.I_mul_I]
lemma JS_real:mbar JS=JS:=by
 rw [JSsimplify]
 ext a b;rcases a with a|a <;>rcases b with b|b <;>fin_cases a <;>fin_cases b <;>
 norm_num [mbar,Γ,radial,off,fourth,sig,pauli,Matrix.fromBlocks,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Complex.I_mul_I,Complex.star_def]
lemma JS_sq:JS*JS= -1:=by
 unfold JS
 have e1:τ 1*τ 1=1:=tau_one_sq
 have e3:τ 3*τ 3=1:=by rw [show τ 3*τ 3=Γ 4*Γ 4 from τ_pair (3:Fin 4) (3:Fin 4),gamma_square]
 have e4:τ 4*τ 4=1:=by rw [show τ 4= -Γ 0 from τ_last,neg_mul,mul_neg,neg_neg,gamma_square]
 calc
  _=τ 1*τ 3*(τ 4*τ 1)*τ 3*τ 4:=by noncomm_ring
  _= -(τ 1*(τ 3*τ 1)*τ 4*τ 3*τ 4):=by rw [tau_anti_wall 4 1 (by decide)];noncomm_ring
  _=τ 1*τ 1*τ 3*τ 4*τ 3*τ 4:=by rw [tau_anti_wall 3 1 (by decide)];noncomm_ring
  _=τ 3*(τ 4*τ 3)*τ 4:=by rw [e1,one_mul];noncomm_ring
  _= -((τ 3*τ 3)*(τ 4*τ 4)):=by rw [tau_anti_wall 4 3 (by decide)];noncomm_ring
  _=_:=by rw [e3,e4,one_mul]
lemma JA_H_anti:diracH*JA= -(JA*diracH):=by
 unfold diracH JA
 rw [show ga 2=Γ 2 by simp [ga,scaleA],mul_smul_comm,smul_mul_assoc,gamma_anti (by decide:(0:Fin 5)≠2),smul_neg]

#print axioms f1_quaternion
#print axioms JA_skew
#print axioms JS_skew
#print axioms JA_real
#print axioms JS_real
#print axioms JA_sq
#print axioms JS_sq
#print axioms JA_H_anti
end AdS5CFT4.SUSY.IIBSpin.F1OSp
