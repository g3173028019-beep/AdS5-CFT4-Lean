import AdS5CFT4.SUSY.TensorTorusSupertranslation
/-! Genuine Spin(2) action in the explicit six-dimensional
chiral spin representation; its two four-dimensional
Weyl blocks carry inverse phases. The corresponding
orthonormal torus momentum rotates by the squared phase,
and the 4d momentum is unchanged. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.TensorSpin

def spinRot (v:ℂ):M4:=Matrix.diagonal (![v,v,v⁻¹,v⁻¹]:Fin 4→ℂ)
def rotateMomentum(p:Momentum6)(v:ℂ):Momentum6:=
 ⟨p.p,(v^2*eta p).re,(v^2*eta p).im⟩
lemma eta_rotate(p:Momentum6)(v:ℂ):eta (rotateMomentum p v)=v^2*eta p:=by
 change (↑((v^2*eta p).re):ℂ)+Complex.I*(↑((v^2*eta p).im):ℂ)=v^2*eta p
 rw [mul_comm Complex.I]
 exact Complex.re_add_im _
lemma conjugate_eta(p:Momentum6):etaBar p=star (eta p):=by
 simp [eta,etaBar,Complex.star_def,map_add,map_mul,Complex.conj_I,sub_eq_add_neg]
lemma unit_conj_inv(v:ℂ)(h:Complex.normSq v=1):star v=v⁻¹:=by
 have E:star v*v=1:=by
  rw [Complex.star_def,mul_comm,Complex.mul_conj,h,Complex.ofReal_one]
 exact eq_inv_of_mul_eq_one_left E
lemma etaBar_rotate(p:Momentum6)(v:ℂ)(h:Complex.normSq v=1):
 etaBar (rotateMomentum p v)=(v⁻¹)^2*etaBar p:=by
 rw [conjugate_eta,eta_rotate,star_mul,star_pow,unit_conj_inv _ h,←conjugate_eta];ring
theorem actual_momentum_rotation(p:Momentum6)(v:ℂ)(h:Complex.normSq v=1):
 spinRot v*z6 p*(spinRot v)ᵀ=z6 (rotateMomentum p v):=by
 have H:v≠0:=by intro H;rw [H,map_zero] at h;norm_num at h
 have E:=eta_rotate p v
 have F:=etaBar_rotate p v h
 have T:(spinRot v)ᵀ=spinRot v:=by
  ext i j;fin_cases i <;>fin_cases j <;>simp [spinRot]
 rw [T]
 ext a b
 fin_cases a <;>fin_cases b <;>
 simp [spinRot,Matrix.diagonal_mul,Matrix.mul_diagonal,z6,skew,E,F] <;>
 (try simp only [rotateMomentum]) <;>
 (field_simp [H] <;> ring)
theorem actual_reality_rotation(v:ℂ)(h:Complex.normSq v=1):
 J*conjMat (spinRot v)=spinRot v*J:=by
 have E:(starRingEnd ℂ) v=v⁻¹:=unit_conj_inv v h
 ext i j
 fin_cases i <;>fin_cases j <;>
 simp [J,conjMat,spinRot,Matrix.mul_apply,Fin.sum_univ_four,E]
theorem actual_rotation_mass(p:Momentum6)(v:ℂ)(h:Complex.normSq v=1):
 sq6 (rotateMomentum p v)=sq6 p:=by
 have E:Complex.normSq (eta (rotateMomentum p v))=Complex.normSq (eta p):=by
  rw [eta_rotate,Complex.normSq_mul,map_pow,h,one_pow,one_mul]
 have F:=actual_central_norm (rotateMomentum p v)
 rw [actual_central_norm p,F] at E
 unfold sq6
 change p.p.square+ (rotateMomentum p v).u^2 + (rotateMomentum p v).v^2=_
 linarith only [E]
#print axioms actual_momentum_rotation
#print axioms actual_reality_rotation
#print axioms actual_rotation_mass
end AdS5CFT4.SUSY.TensorSpin
