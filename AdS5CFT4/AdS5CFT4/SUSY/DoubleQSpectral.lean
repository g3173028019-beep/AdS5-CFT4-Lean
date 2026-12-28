import AdS5CFT4.SUSY.DoubleQTensor
import AdS5CFT4.SUSY.DoubletonFixedDegree
/-! Actual two-site nonnegative H spectrum; finite-support inverse
and measured product harmonic projector. The same spectral argument
as the one-site Hodge construction applies to the true tensor basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
def dDiag(f:ℕ→ℂ):DOp:=doubleBasis.constr ℂ (fun p=>f (dEig p) • doubleBasis p)
lemma dDiag_read(f:ℕ→ℂ)(p:DoubleOcc):dDiag f (doubleBasis p)=f (dEig p) • doubleBasis p:=by
 simp [dDiag]
lemma dDiag_coord(f:ℕ→ℂ)(p:DoubleOcc)(v:DoubleFock):
 doubleCoord p (dDiag f v)=f (dEig p)*doubleCoord p v:=by
 have H:(doubleCoord p).comp (dDiag f)=f (dEig p) • doubleCoord p:=by
  apply doubleBasis.ext;intro r
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,dDiag_read,map_smul,doubleCoord_basis,smul_eq_mul]
  by_cases E:r=p <;>simp [E]
 exact LinearMap.congr_fun H v
lemma hTwo_coord(p:DoubleOcc)(v:DoubleFock):
 doubleCoord p (hTwo v)=(dEig p:ℂ)*doubleCoord p v:=by
 have H:hTwo=dDiag (fun n=>(n:ℂ)):=by
  apply doubleBasis.ext;intro r;rw [hTwo_basis,dDiag_read]
 rw [H,dDiag_coord]
lemma dDiag_eigen(f:ℕ→ℂ)(v:DoubleFock)(n:ℕ)(h:hTwo v=(n:ℂ) • v):
 dDiag f v=f n • v:=by
 apply doubleBasis.repr.injective
 ext p
 change doubleCoord p (dDiag f v)=doubleCoord p (f n • v)
 rw [dDiag_coord,map_smul,smul_eq_mul]
 by_cases E:dEig p=n
 · rw [E]
 · have C:=congrArg (doubleCoord p) h
   rw [hTwo_coord,map_smul,smul_eq_mul] at C
   have N:(dEig p:ℂ)-(n:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast E)
   have Z:((dEig p:ℂ)-(n:ℂ))*doubleCoord p v=0:=by linear_combination C
   rw [(mul_eq_zero.mp Z).resolve_left N,mul_zero,mul_zero]
theorem dDiag_comm(f:ℕ→ℂ)(A:DOp)(h:A*hTwo=hTwo*A):
 A*dDiag f=dDiag f*A:=by
 apply doubleBasis.ext
 intro p
 rw [Module.End.mul_apply,Module.End.mul_apply,dDiag_read,map_smul]
 symm
 apply dDiag_eigen
 rw [←Module.End.mul_apply,←h,Module.End.mul_apply,hTwo_basis,map_smul]
def dInv:DOp:=dDiag (fun n=>(n:ℂ)⁻¹)
def dProj:DOp:=dDiag (fun n=>if n=0 then 1 else 0)
theorem dProj_tensor:dProj=TensorProduct.map hProj hProj:=by
 apply doubleBasis.ext
 rintro ⟨s,t⟩
 rw [dProj,dDiag_read,doubleBasis_read,TensorProduct.map_tmul,hProj,diagMap_read,diagMap_read]
 unfold dEig
 by_cases H:hEig s=0 <;>by_cases T:hEig t=0 <;>simp [H,T]
theorem dInv_identity(v:DoubleFock):hTwo (dInv v)=v-dProj v:=by
 apply doubleBasis.repr.injective
 ext p
 change doubleCoord p (hTwo (dInv v))=doubleCoord p (v-dProj v)
 rw [hTwo_coord,dInv,dDiag_coord,map_sub,dProj,dDiag_coord]
 by_cases H:dEig p=0
 · simp [H]
 · have N:(dEig p:ℂ)≠0:=by exact_mod_cast H
   rw [←mul_assoc,mul_inv_cancel₀ N]
   simp [H]
theorem dProj_h_zero(v:DoubleFock):hTwo (dProj v)=0:=by
 have E:hTwo*dProj=0:=by
  apply doubleBasis.ext;intro p
  rw [Module.End.mul_apply,dProj,dDiag_read,map_smul,hTwo_basis,smul_smul]
  by_cases H:dEig p=0 <;>simp [H]
 exact LinearMap.congr_fun E v
theorem dProj_harmonic(v:DoubleFock)(h:hTwo v=0):dProj v=v:=by
 have H:hTwo v=((0:ℕ):ℂ) • v:=by simp [h]
 simpa [dProj] using dDiag_eigen (fun n=>if n=0 then 1 else 0) v 0 H
theorem dProj_q_zero(v:DoubleFock):qTwo (dProj v)=0:=by
 have E:qTwo*dProj=0:=by
  rw [dProj_tensor]
  apply TensorProduct.ext'
  intro u v
  simp only [Module.End.mul_apply,TensorProduct.map_tmul,qTwo_read,proj_closed,
    TensorProduct.zero_tmul,TensorProduct.tmul_zero,add_zero,LinearMap.zero_apply]
 exact LinearMap.congr_fun E v
theorem dProj_exact_zero(v:DoubleFock):dProj (qTwo v)=0:=by
 have H:qTwo*dProj=dProj*qTwo:=dDiag_comm _ _ qTwo_h
 change (dProj*qTwo) v=0
 rw [←H]
 exact dProj_q_zero v
theorem d_closed_decomp(v:DoubleFock)(h:qTwo v=0):
 v=dProj v+qTwo (sTwo (dInv v)):=by
 have C:qTwo (dInv v)=0:=by
  change (qTwo*dInv) v=0
  rw [show qTwo*dInv=dInv*qTwo from dDiag_comm _ _ qTwo_h,Module.End.mul_apply,h,map_zero]
 have E:=LinearMap.congr_fun hTwo_anticomm (dInv v)
 change qTwo (sTwo (dInv v))+sTwo (qTwo (dInv v))=hTwo (dInv v) at E
 rw [C,map_zero,add_zero,dInv_identity] at E
 rw [E]
 abel
theorem d_harmonic_unique(v w:DoubleFock)(hv:hTwo v=0)(hw:hTwo w=0)
 (h:∃u:DoubleFock,qTwo u=v-w):v=w:=by
 obtain ⟨u,H⟩:=h
 have E:=congrArg dProj H
 rw [dProj_exact_zero,map_sub,dProj_harmonic v hv,dProj_harmonic w hw] at E
 exact sub_eq_zero.mp E.symm
#print axioms dDiag_comm
#print axioms dProj_tensor
#print axioms dInv_identity
#print axioms dProj_h_zero
#print axioms dProj_exact_zero
#print axioms d_closed_decomp
#print axioms d_harmonic_unique
end AdS5CFT4.SUSY.Singleton.IndexDifferential
