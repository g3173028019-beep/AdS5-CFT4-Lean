import AdS5CFT4.SUSY.OnShell
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Actual one-site Bargmann/exterior oscillator module for the free
N=4 letter representation. Beisert hep-th/0307015 §4.1–4.2,
especially (4.9),(4.11). The bosonic two Weyl doublets act by
multiplication/partial differentiation on honest polynomials of four
variables; the fermionic quartet reuses the actual exterior CAR of
OnShell. All maps act on arbitrary finite polynomial superpositions
via the tensor product, not a finite occupancy cutoff. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open MvPolynomial
open scoped TensorProduct

abbrev BI:=Sum (Fin 2) (Fin 2)
abbrev Bos:=MvPolynomial BI ℂ
abbrev Fock:=Bos ⊗[ℂ] Multiplet
abbrev Op:=Module.End ℂ Fock

def bCreate(i:BI):Op:=
 TensorProduct.map (LinearMap.mulLeft ℂ (X i:Bos)) LinearMap.id
def bAnnih(i:BI):Op:=
 TensorProduct.map (pderiv (R:=ℂ) i).toLinearMap LinearMap.id

def fCreate(a:Fin 4):Op:=
 TensorProduct.map LinearMap.id
   (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (rBasis a)))
def fAnnih(a:Fin 4):Op:=
 TensorProduct.map LinearMap.id (insert (rCovector a))

@[simp] lemma bCreate_tmul(i:BI)(p:Bos)(v:Multiplet):
 bCreate i (p ⊗ₜ[ℂ] v)=(X i*p) ⊗ₜ[ℂ] v:=by
 simp [bCreate]
@[simp] lemma bAnnih_tmul(i:BI)(p:Bos)(v:Multiplet):
 bAnnih i (p ⊗ₜ[ℂ] v)=pderiv i p ⊗ₜ[ℂ] v:=by
 simp [bAnnih]
@[simp] lemma fCreate_tmul(a:Fin 4)(p:Bos)(v:Multiplet):
 fCreate a (p ⊗ₜ[ℂ] v)=p ⊗ₜ[ℂ] wedge (rBasis a) v:=by
 simp [fCreate,wedge]
@[simp] lemma fAnnih_tmul(a:Fin 4)(p:Bos)(v:Multiplet):
 fAnnih a (p ⊗ₜ[ℂ] v)=p ⊗ₜ[ℂ] insert (rCovector a) v:=by
 simp [fAnnih]

theorem bos_create_comm(i j:BI):bCreate i*bCreate j=bCreate j*bCreate i:=by
 apply TensorProduct.ext'
 intro p v
 simp only [Module.End.mul_apply,bCreate_tmul]
 rw [←mul_assoc,←mul_assoc,mul_comm (X i) (X j)]

theorem bos_annih_comm(i j:BI):bAnnih i*bAnnih j=bAnnih j*bAnnih i:=by
 apply TensorProduct.ext'
 intro p v
 simp only [Module.End.mul_apply,bAnnih_tmul,pderiv_comm i j]

theorem bos_CCR(i j:BI):bAnnih i*bCreate j-bCreate j*bAnnih i=
 (if i=j then 1 else 0):=by
 apply TensorProduct.ext'
 intro p v
 simp only [LinearMap.sub_apply,Module.End.mul_apply,bCreate_tmul,bAnnih_tmul,
  ←TensorProduct.sub_tmul,pderiv_mul,add_sub_cancel_right,pderiv_X]
 by_cases h:i=j
 · subst j
   simp
 · simp [h,Ne.symm h]

theorem ferm_create_anti(a b:Fin 4):fCreate a*fCreate b+fCreate b*fCreate a=0:=by
 apply TensorProduct.ext'
 intro p v
 simp only [LinearMap.add_apply,Module.End.mul_apply,fCreate_tmul,←TensorProduct.tmul_add,
  wedge_wedge,TensorProduct.tmul_zero,LinearMap.zero_apply]

theorem ferm_annih_anti(a b:Fin 4):fAnnih a*fAnnih b+fAnnih b*fAnnih a=0:=by
 apply TensorProduct.ext'
 intro p v
 simp only [LinearMap.add_apply,Module.End.mul_apply,fAnnih_tmul,←TensorProduct.tmul_add,
  insert_insert,TensorProduct.tmul_zero,LinearMap.zero_apply]

theorem ferm_CAR(a b:Fin 4):fAnnih a*fCreate b+fCreate b*fAnnih a=
 (if a=b then 1 else 0):=by
 apply TensorProduct.ext'
 intro p v
 simp only [LinearMap.add_apply,Module.End.mul_apply,fCreate_tmul,fAnnih_tmul,
  ←TensorProduct.tmul_add]
 rw [add_comm, wedge_insert, rPairing]
 by_cases h:a=b
 · subst b;simp
 · simp [h,Ne.symm h]

theorem bos_ferm_C_C(i:BI)(a:Fin 4):bCreate i*fCreate a=fCreate a*bCreate i:=by
 apply TensorProduct.ext';intro p v;simp [Module.End.mul_apply]
theorem bos_ferm_C_A(i:BI)(a:Fin 4):bCreate i*fAnnih a=fAnnih a*bCreate i:=by
 apply TensorProduct.ext';intro p v;simp [Module.End.mul_apply]
theorem bos_ferm_A_C(i:BI)(a:Fin 4):bAnnih i*fCreate a=fCreate a*bAnnih i:=by
 apply TensorProduct.ext';intro p v;simp [Module.End.mul_apply]
theorem bos_ferm_A_A(i:BI)(a:Fin 4):bAnnih i*fAnnih a=fAnnih a*bAnnih i:=by
 apply TensorProduct.ext';intro p v;simp [Module.End.mul_apply]

def vacuum:Fock:=1 ⊗ₜ[ℂ] 1

theorem bos_vacuum(i:BI):bAnnih i vacuum=0:=by simp [vacuum,pderiv_one]
theorem ferm_vacuum(a:Fin 4):fAnnih a vacuum=0:=by simp [vacuum,insert]

#print axioms bos_CCR
#print axioms ferm_CAR
#print axioms bos_ferm_C_C
#print axioms bos_ferm_C_A
#print axioms bos_ferm_A_C
#print axioms bos_ferm_A_A
#print axioms bos_vacuum
#print axioms ferm_vacuum
end AdS5CFT4.SUSY.Singleton
