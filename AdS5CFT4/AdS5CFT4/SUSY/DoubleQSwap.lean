import AdS5CFT4.SUSY.DoubleQSpectral
/-! True graded tensor-factor interchange. A parity-even letter is
exchanged without sign; two parity-odd letters get a minus sign,
computed from the actual singleton exterior parity projector. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
def paritySign(p:Bool):ℂ:=if p then -1 else 1
def swapSign(p q:Bool):ℂ:=if p && q then -1 else 1
lemma parityFlag(n:ℕ):∃p:Bool,(-1:ℂ)^n=paritySign p:=by
 induction n with
 | zero=>exact ⟨false,by simp [paritySign]⟩
 | succ n ih=>
   obtain ⟨p,h⟩:=ih
   refine ⟨!p,?_⟩
   cases p <;>simp [pow_succ,h,paritySign]
def oddProj:Op:=(1/2:ℂ) • (1-parityOp)
lemma oddProj_read(p:Bool)(v:Fock)(h:parityOp v=paritySign p • v):
 oddProj v=if p then v else 0:=by
 unfold oddProj
 rw [LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,h]
 cases p <;>simp [paritySign] <;>module
def plainSwap:DOp:=(TensorProduct.comm ℂ Fock Fock).toLinearMap
def bothOdd:DOp:=TensorProduct.map oddProj oddProj
def gradedSwap:DOp where
 toFun v:=plainSwap v-(2:ℂ) • plainSwap (bothOdd v)
 map_add' u v:=by
  simp only [map_add,smul_add]; abel
 map_smul' c v:=by
  simp only [map_smul,smul_sub,RingHom.id_apply]
  rw [smul_comm (2:ℂ) c]
lemma gradedSwap_eigen(p q:Bool)(u v:Fock)
 (hu:parityOp u=paritySign p • u)(hv:parityOp v=paritySign q • v):
 gradedSwap (u ⊗ₜ[ℂ] v)=swapSign p q • (v ⊗ₜ[ℂ] u):=by
 change plainSwap (u ⊗ₜ[ℂ] v)-(2:ℂ) • plainSwap (bothOdd (u ⊗ₜ[ℂ] v))=_
 simp only [plainSwap,bothOdd,LinearEquiv.coe_coe,
   TensorProduct.comm_tmul,TensorProduct.map_tmul,oddProj_read p u hu,oddProj_read q v hv]
 cases p <;>cases q <;>simp [swapSign] <;>module
lemma signed_eigen(t:Occupation)(p:Bool)(h:(-1:ℂ)^t.2.card=paritySign p):
 parityOp (basis t)=paritySign p • basis t:=by rw [parity_read,h]
theorem gradedSwap_invol:gradedSwap*gradedSwap=1:=by
 apply doubleBasis.ext
 rintro ⟨s,t⟩
 obtain ⟨p,hp⟩:=parityFlag s.2.card
 obtain ⟨q,hq⟩:=parityFlag t.2.card
 rw [doubleBasis_read,Module.End.mul_apply,gradedSwap_eigen p q _ _ (signed_eigen s p hp) (signed_eigen t q hq),
     map_smul,gradedSwap_eigen q p _ _ (signed_eigen t q hq) (signed_eigen s p hp),smul_smul]
 cases p <;>cases q <;>simp [swapSign]
lemma odd_flip(A:Op)(h:parityOp*A= -(A*parityOp))(p:Bool)(u:Fock)
 (hu:parityOp u=paritySign p • u):
 parityOp (A u)=paritySign (!p) • A u:=by
 have H:=LinearMap.congr_fun h u
 change parityOp (A u)= -(A (parityOp u)) at H
 rw [H,hu,map_smul]
 cases p <;>simp [paritySign] <;>module
def oddTwo(A:Op):DOp:=TensorProduct.map A LinearMap.id+TensorProduct.map parityOp A
lemma oddTwo_read(A:Op)(u v:Fock):oddTwo A (u ⊗ₜ[ℂ] v)=A u ⊗ₜ[ℂ] v+parityOp u ⊗ₜ[ℂ] A v:=by simp [oddTwo]
theorem gradedSwap_odd(A:Op)(h:parityOp*A= -(A*parityOp)):
 gradedSwap*oddTwo A=oddTwo A*gradedSwap:=by
 apply doubleBasis.ext
 rintro ⟨s,t⟩
 obtain ⟨p,hp⟩:=parityFlag s.2.card
 obtain ⟨q,hq⟩:=parityFlag t.2.card
 let u:=basis s;let v:=basis t
 have hu:parityOp u=paritySign p • u:=signed_eigen s p hp
 have hv:parityOp v=paritySign q • v:=signed_eigen t q hq
 rw [doubleBasis_read]
 change gradedSwap (oddTwo A (u ⊗ₜ[ℂ] v))=oddTwo A (gradedSwap (u ⊗ₜ[ℂ] v))
 rw [oddTwo_read,map_add,hu,←TensorProduct.smul_tmul',map_smul,
   gradedSwap_eigen (!p) q _ _ (odd_flip A h p u hu) hv,
   gradedSwap_eigen p (!q) _ _ hu (odd_flip A h q v hv),
   gradedSwap_eigen p q _ _ hu hv,map_smul,oddTwo_read,hv,←TensorProduct.smul_tmul',
   smul_add,smul_smul,smul_smul]
 cases p <;>cases q <;>simp [swapSign,paritySign] <;>module
theorem gradedSwap_q:gradedSwap*qTwo=qTwo*gradedSwap:=gradedSwap_odd qOp parity_q
theorem gradedSwap_s:gradedSwap*sTwo=sTwo*gradedSwap:=gradedSwap_odd sOp parity_s
theorem gradedSwap_h:gradedSwap*hTwo=hTwo*gradedSwap:=by
 rw [←hTwo_anticomm]
 calc _=(gradedSwap*qTwo)*sTwo+(gradedSwap*sTwo)*qTwo:=by noncomm_ring
      _=_:=by rw [gradedSwap_q,gradedSwap_s];rw [mul_assoc,gradedSwap_s,mul_assoc,gradedSwap_q];noncomm_ring
theorem gradedSwap_left(A:Op)(h:parityOp*A=A*parityOp):
 gradedSwap*TensorProduct.map A LinearMap.id=TensorProduct.map LinearMap.id A*gradedSwap:=by
 apply doubleBasis.ext
 rintro ⟨s,t⟩
 obtain ⟨p,hp⟩:=parityFlag s.2.card
 obtain ⟨q,hq⟩:=parityFlag t.2.card
 have hu:=signed_eigen s p hp
 have hv:=signed_eigen t q hq
 have H:parityOp (A (basis s))=paritySign p • A (basis s):=by
  change (parityOp*A) (basis s)=_
  rw [h,Module.End.mul_apply,hu,map_smul]
 rw [doubleBasis_read,Module.End.mul_apply,Module.End.mul_apply,TensorProduct.map_tmul,LinearMap.id_apply,
   gradedSwap_eigen p q _ _ H hv,gradedSwap_eigen p q _ _ hu hv,map_smul,TensorProduct.map_tmul,LinearMap.id_apply]
theorem gradedSwap_right(A:Op)(h:parityOp*A=A*parityOp):
 gradedSwap*TensorProduct.map LinearMap.id A=TensorProduct.map A LinearMap.id*gradedSwap:=by
 apply doubleBasis.ext
 rintro ⟨s,t⟩
 obtain ⟨p,hp⟩:=parityFlag s.2.card
 obtain ⟨q,hq⟩:=parityFlag t.2.card
 have hu:=signed_eigen s p hp
 have hv:=signed_eigen t q hq
 have H:parityOp (A (basis t))=paritySign q • A (basis t):=by
  change (parityOp*A) (basis t)=_
  rw [h,Module.End.mul_apply,hv,map_smul]
 rw [doubleBasis_read,Module.End.mul_apply,Module.End.mul_apply,TensorProduct.map_tmul,LinearMap.id_apply,
   gradedSwap_eigen p q _ _ hu H,gradedSwap_eigen p q _ _ hu hv,map_smul,TensorProduct.map_tmul,LinearMap.id_apply]
#print axioms gradedSwap_eigen
#print axioms gradedSwap_invol
#print axioms gradedSwap_q
#print axioms gradedSwap_s
#print axioms gradedSwap_h
#print axioms gradedSwap_left
#print axioms gradedSwap_right
end AdS5CFT4.SUSY.Singleton.IndexDifferential
