import AdS5CFT4.SUSY.DoubleQParity
/-! Actual graded two-singleton operator complex. The signs use the
measured exterior parity of the first site. Pure tensor evaluation
extends the nilpotent Q, its companion S, their anticommutator and
both physical central constraints to unrestricted algebraic tensors. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Matrix BigOperators
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
abbrev DOp:=Module.End ℂ DoubleFock
def qTwo:DOp:=TensorProduct.map qOp LinearMap.id+TensorProduct.map parityOp qOp
def sTwo:DOp:=TensorProduct.map sOp LinearMap.id+TensorProduct.map parityOp sOp
def hTwo:DOp:=doubleOp hOp
def cLeft:DOp:=TensorProduct.map central LinearMap.id
def cRight:DOp:=TensorProduct.map LinearMap.id central
lemma qTwo_read(u v:Fock):qTwo (u ⊗ₜ[ℂ] v)=qOp u ⊗ₜ[ℂ] v+parityOp u ⊗ₜ[ℂ] qOp v:=by
 simp [qTwo]
lemma sTwo_read(u v:Fock):sTwo (u ⊗ₜ[ℂ] v)=sOp u ⊗ₜ[ℂ] v+parityOp u ⊗ₜ[ℂ] sOp v:=by
 simp [sTwo]
lemma hTwo_read(u v:Fock):hTwo (u ⊗ₜ[ℂ] v)=hOp u ⊗ₜ[ℂ] v+u ⊗ₜ[ℂ] hOp v:=by
 simp [hTwo,doubleOp]
lemma cLeft_read(u v:Fock):cLeft (u ⊗ₜ[ℂ] v)=central u ⊗ₜ[ℂ] v:=by simp [cLeft]
lemma cRight_read(u v:Fock):cRight (u ⊗ₜ[ℂ] v)=u ⊗ₜ[ℂ] central v:=by simp [cRight]
lemma q_zero(u:Fock):qOp (qOp u)=0:=LinearMap.congr_fun q_square u
lemma s_zero(u:Fock):sOp (sOp u)=0:=LinearMap.congr_fun s_square u
lemma parity_twice(u:Fock):parityOp (parityOp u)=u:=LinearMap.congr_fun parity_square u
lemma q_parity(u:Fock):qOp (parityOp u)= -(parityOp (qOp u)):=by
 have E:=LinearMap.congr_fun parity_q u
 change parityOp (qOp u)= -(qOp (parityOp u)) at E
 rw [E,neg_neg]
lemma s_parity(u:Fock):sOp (parityOp u)= -(parityOp (sOp u)):=by
 have E:=LinearMap.congr_fun parity_s u
 change parityOp (sOp u)= -(sOp (parityOp u)) at E
 rw [E,neg_neg]
lemma h_point(u:Fock):qOp (sOp u)+sOp (qOp u)=hOp u:=LinearMap.congr_fun h_anticomm u
theorem qTwo_square:qTwo*qTwo=0:=by
 apply TensorProduct.ext'
 intro u v
 simp only [Module.End.mul_apply,LinearMap.zero_apply,qTwo_read,map_add,q_zero,q_parity,
   parity_twice,TensorProduct.zero_tmul,TensorProduct.tmul_zero,TensorProduct.neg_tmul,zero_add,add_zero]
 abel
theorem sTwo_square:sTwo*sTwo=0:=by
 apply TensorProduct.ext'
 intro u v
 simp only [Module.End.mul_apply,LinearMap.zero_apply,sTwo_read,map_add,s_zero,s_parity,
   parity_twice,TensorProduct.zero_tmul,TensorProduct.tmul_zero,TensorProduct.neg_tmul,zero_add,add_zero]
 abel
theorem hTwo_anticomm:qTwo*sTwo+sTwo*qTwo=hTwo:=by
 apply TensorProduct.ext'
 intro u v
 simp only [LinearMap.add_apply,Module.End.mul_apply,qTwo_read,sTwo_read,map_add,
   q_parity,s_parity,parity_twice,TensorProduct.neg_tmul,hTwo_read]
 calc
  _=(qOp (sOp u)+sOp (qOp u)) ⊗ₜ[ℂ] v+u ⊗ₜ[ℂ] (qOp (sOp v)+sOp (qOp v)):=by
    rw [TensorProduct.add_tmul,TensorProduct.tmul_add];abel
  _=_:=by rw [h_point,h_point]
theorem qTwo_h:qTwo*hTwo=hTwo*qTwo:=by
 rw [←hTwo_anticomm]
 calc _=qTwo*qTwo*sTwo+qTwo*sTwo*qTwo:=by noncomm_ring
      _=qTwo*sTwo*qTwo+sTwo*(qTwo*qTwo):=by rw [qTwo_square];simp
      _=_:=by noncomm_ring
theorem sTwo_h:sTwo*hTwo=hTwo*sTwo:=by
 rw [←hTwo_anticomm]
 calc _=sTwo*qTwo*sTwo+sTwo*sTwo*qTwo:=by noncomm_ring
      _=qTwo*(sTwo*sTwo)+sTwo*qTwo*sTwo:=by rw [sTwo_square];simp
      _=_:=by noncomm_ring
lemma central_q(u:Fock):central (qOp u)=qOp (central u):=LinearMap.congr_fun q_c u
lemma central_s(u:Fock):central (sOp u)=sOp (central u):=LinearMap.congr_fun s_c u
lemma central_parity(u:Fock):central (parityOp u)=parityOp (central u):=(LinearMap.congr_fun parity_c u).symm
theorem cLeft_q:cLeft*qTwo=qTwo*cLeft:=by
 apply TensorProduct.ext'
 intro u v
 simp only [Module.End.mul_apply,qTwo_read,cLeft_read,map_add,central_q,central_parity]
theorem cRight_q:cRight*qTwo=qTwo*cRight:=by
 apply TensorProduct.ext'
 intro u v
 simp only [Module.End.mul_apply,qTwo_read,cRight_read,map_add,central_q]
theorem cLeft_s:cLeft*sTwo=sTwo*cLeft:=by
 apply TensorProduct.ext'
 intro u v
 simp only [Module.End.mul_apply,sTwo_read,cLeft_read,map_add,central_s,central_parity]
theorem cRight_s:cRight*sTwo=sTwo*cRight:=by
 apply TensorProduct.ext'
 intro u v
 simp only [Module.End.mul_apply,sTwo_read,cRight_read,map_add,central_s]
theorem cLeft_h:cLeft*hTwo=hTwo*cLeft:=by
 rw [←hTwo_anticomm]
 calc _=(cLeft*qTwo)*sTwo+(cLeft*sTwo)*qTwo:=by noncomm_ring
      _=_:=by rw [cLeft_q,cLeft_s];rw [mul_assoc,cLeft_s,mul_assoc,cLeft_q];noncomm_ring
theorem cRight_h:cRight*hTwo=hTwo*cRight:=by
 rw [←hTwo_anticomm]
 calc _=(cRight*qTwo)*sTwo+(cRight*sTwo)*qTwo:=by noncomm_ring
      _=_:=by rw [cRight_q,cRight_s];rw [mul_assoc,cRight_s,mul_assoc,cRight_q];noncomm_ring
def dEig(p:DoubleOcc):ℕ:=hEig p.1+hEig p.2
lemma doubleBasis_read(p:DoubleOcc):doubleBasis p=basis p.1 ⊗ₜ[ℂ] basis p.2:=by
 rcases p with ⟨a,b⟩;simp [doubleBasis]
theorem hTwo_basis(p:DoubleOcc):hTwo (doubleBasis p)=(dEig p:ℂ) • doubleBasis p:=by
 rw [doubleBasis_read,hTwo_read,h_read,h_read,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul]
 simp [dEig]
#print axioms qTwo_square
#print axioms sTwo_square
#print axioms hTwo_anticomm
#print axioms qTwo_h
#print axioms sTwo_h
#print axioms cLeft_q
#print axioms cRight_q
#print axioms cLeft_h
#print axioms cRight_h
#print axioms hTwo_basis
end AdS5CFT4.SUSY.Singleton.IndexDifferential
