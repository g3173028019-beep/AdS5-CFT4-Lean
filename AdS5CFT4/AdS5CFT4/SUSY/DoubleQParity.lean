import AdS5CFT4.SUSY.SingletonIndexTraceResult
import AdS5CFT4.SUSY.DoubletonTensorTower
/-! Actual fermion parity of the singleton Fock and its sign on the
selected odd Q and S. The parity is measured on the exterior basis;
the graded coproduct will use this real operator, not a scalar
attached to unspecified multiplets. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false
def parityOp:Op:=basis.constr ℂ (fun t=>(-1:ℂ)^t.2.card • basis t)
theorem parity_read(t:Occupation):parityOp (basis t)=(-1:ℂ)^t.2.card • basis t:=by
 simp [parityOp]
theorem parity_square:parityOp*parityOp=1:=by
 apply basis.ext;intro t
 rw [Module.End.mul_apply,parity_read,map_smul,parity_read,smul_smul,←pow_add,
     show t.2.card+t.2.card=2*t.2.card by omega,pow_mul]
 simp
theorem parity_bCreate(i:BI):parityOp*bCreate i=bCreate i*parityOp:=by
 apply basis.ext
 rintro ⟨m,s⟩
 rw [Module.End.mul_apply,Module.End.mul_apply,create_basis,parity_read,parity_read,map_smul,create_basis]
theorem parity_bAnnih(i:BI):parityOp*bAnnih i=bAnnih i*parityOp:=by
 apply basis.ext
 rintro ⟨m,s⟩
 rw [Module.End.mul_apply,Module.End.mul_apply,annih_basis,parity_read,map_smul,parity_read,map_smul,annih_basis,smul_comm]
theorem parity_fCreate(a:Fin 4):parityOp*fCreate a= -(fCreate a*parityOp):=by
 apply basis.ext
 rintro ⟨m,s⟩
 rw [Module.End.mul_apply,LinearMap.neg_apply,Module.End.mul_apply,fCreate_basis,parity_read,
     map_smul,parity_read,map_smul,fCreate_basis]
 by_cases H:a∈s
 · simp [fermSign_present _ _ H]
 · rw [card_insert_of_notMem H,pow_succ]
   simp only [smul_smul,neg_smul]
   module
theorem parity_fAnnih(a:Fin 4):parityOp*fAnnih a= -(fAnnih a*parityOp):=by
 apply basis.ext
 rintro ⟨m,s⟩
 rw [Module.End.mul_apply,LinearMap.neg_apply,Module.End.mul_apply,parity_read,map_smul]
 by_cases H:a∈s
 · rw [fAnnih_basis_present a m s H,map_smul,parity_read]
   rw [show s.card=(s.erase a).card+1 by rw [card_erase_of_mem H];have N:0<s.card:=card_pos.mpr ⟨a,H⟩;omega,
       pow_succ]
   simp only [smul_smul]
   module
 · simp [fAnnih_basis_absent a m s H]
theorem parity_q:parityOp*qOp= -(qOp*parityOp):=by
 apply LinearMap.ext;intro v
 change parityOp (bCreate (.inl 1) (fAnnih 0 v))=
  -(bCreate (.inl 1) (fAnnih 0 (parityOp v)))
 have A(u:Fock):parityOp (bCreate (.inl 1) u)=bCreate (.inl 1) (parityOp u):=
  by simpa only [Module.End.mul_apply] using LinearMap.congr_fun (parity_bCreate (.inl (1:Fin 2))) u
 have B:parityOp (fAnnih 0 v)= -(fAnnih 0 (parityOp v)):=
  by simpa only [Module.End.mul_apply,LinearMap.neg_apply] using LinearMap.congr_fun (parity_fAnnih 0) v
 rw [A,B,map_neg]
theorem parity_s:parityOp*sOp= -(sOp*parityOp):=by
 apply LinearMap.ext;intro v
 change parityOp (fCreate 0 (bAnnih (.inl 1) v))=
  -(fCreate 0 (bAnnih (.inl 1) (parityOp v)))
 have A(u:Fock):parityOp (fCreate 0 u)= -(fCreate 0 (parityOp u)):=
  by simpa only [Module.End.mul_apply,LinearMap.neg_apply] using LinearMap.congr_fun (parity_fCreate 0) u
 have B:parityOp (bAnnih (.inl 1) v)=bAnnih (.inl 1) (parityOp v):=
  by simpa only [Module.End.mul_apply] using LinearMap.congr_fun (parity_bAnnih (.inl (1:Fin 2))) v
 rw [A,B]
theorem parity_h:parityOp*hOp=hOp*parityOp:=by
 apply basis.ext;intro t
 rw [Module.End.mul_apply,Module.End.mul_apply,parity_read,h_read,map_smul,parity_read,map_smul,h_read,smul_comm]
theorem parity_c:parityOp*central=central*parityOp:=by
 apply basis.ext
 rintro ⟨m,s⟩
 rw [Module.End.mul_apply,Module.End.mul_apply,parity_read,central_read,map_smul,parity_read,map_smul,central_read,smul_comm]
theorem q_c:central*qOp=qOp*central:=by
 have E:qOp=E (aIdx 1) (cIdx 0):=(physical_generators 1 0 0).2.2.1.symm
 rw [E,central_comm]
theorem s_c:central*sOp=sOp*central:=by
 have E:sOp=E (cIdx 0) (aIdx 1):=(physical_generators 1 0 0).2.2.2.1.symm
 rw [E,central_comm]
theorem h_c:central*hOp=hOp*central:=by
 apply basis.ext
 rintro ⟨m,s⟩
 rw [Module.End.mul_apply,Module.End.mul_apply,h_read,central_read,map_smul,central_read,map_smul,h_read,smul_comm]
#print axioms parity_square
#print axioms parity_q
#print axioms parity_s
#print axioms parity_h
#print axioms parity_c
#print axioms q_c
#print axioms s_c
#print axioms h_c
end AdS5CFT4.SUSY.Singleton.IndexDifferential
