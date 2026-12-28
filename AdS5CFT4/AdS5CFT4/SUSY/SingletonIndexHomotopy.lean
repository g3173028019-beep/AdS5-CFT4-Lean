import AdS5CFT4.SUSY.SingletonIndexDifferential
/-! Diagonal inverse and harmonic projector of the actual selected
free BPS Hamiltonian. These act on arbitrary finite Fock support,
without cutoffs and with no inverse at its zero eigenspace. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
set_option backward.isDefEq.respectTransparency false
def diagMap(f:ℕ→ℂ):Op:=basis.constr ℂ (fun t=>(f (hEig t)) • basis t)
lemma diagMap_read(f:ℕ→ℂ)(t:Occupation):diagMap f (basis t)=f (hEig t) • basis t:=by
 simp [diagMap]
theorem diagMap_coord(f:ℕ→ℂ)(t:Occupation)(v:Fock):
 coordinate t (diagMap f v)=f (hEig t)*coordinate t v:=by
 have H:(coordinate t).comp (diagMap f)=f (hEig t) • coordinate t:=by
  apply basis.ext
  intro r
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,diagMap_read,map_smul,coord_read,smul_eq_mul]
  by_cases E:r=t <;>simp [E]
 exact LinearMap.congr_fun H v
theorem h_coord(t:Occupation)(v:Fock):
 coordinate t (hOp v)=(hEig t:ℂ)*coordinate t v:=by
 have E:hOp=diagMap (fun n=>(n:ℂ)):=by
  apply basis.ext;intro r;rw [h_read,diagMap_read]
 rw [E,diagMap_coord]
theorem diag_eigen(f:ℕ→ℂ)(v:Fock)(n:ℕ)(h:hOp v=(n:ℂ) • v):
 diagMap f v=f n • v:=by
 apply basis.repr.injective
 ext t
 change coordinate t (diagMap f v)=coordinate t (f n • v)
 rw [diagMap_coord,map_smul,smul_eq_mul]
 by_cases E:hEig t=n
 · rw [E]
 · have C:=congrArg (coordinate t) h
   rw [h_coord,map_smul,smul_eq_mul] at C
   have N:(hEig t:ℂ)-(n:ℂ)≠0:=sub_ne_zero.mpr (by exact_mod_cast E)
   have Z:((hEig t:ℂ)-(n:ℂ))*coordinate t v=0:=by linear_combination C
   rw [(mul_eq_zero.mp Z).resolve_left N,mul_zero,mul_zero]
theorem diag_comm(f:ℕ→ℂ)(A:Op)(h:A*hOp=hOp*A):
 A*diagMap f=diagMap f*A:=by
 apply basis.ext
 intro t
 rw [Module.End.mul_apply,Module.End.mul_apply,diagMap_read,map_smul]
 symm
 apply diag_eigen
 rw [←Module.End.mul_apply,←h,Module.End.mul_apply,h_read,map_smul]
theorem diag_preserves(f:ℕ→ℂ)(v:Fock)(hv:physical v):physical (diagMap f v):=by
 have E:central*diagMap f=diagMap f*central:=by
  apply basis.ext
  rintro ⟨m,s⟩
  rw [Module.End.mul_apply,Module.End.mul_apply,diagMap_read,central_read,
      map_smul,central_read,map_smul,diagMap_read,smul_comm]
 unfold physical at hv ⊢
 rw [←Module.End.mul_apply,E,Module.End.mul_apply,hv,map_zero]
def hInv:Op:=diagMap (fun n=>(n:ℂ)⁻¹)
def hProj:Op:=diagMap (fun n=>if n=0 then 1 else 0)
theorem inv_identity:hOp*hInv=1-hProj:=by
 apply basis.ext
 intro t
 rw [Module.End.mul_apply,hInv,diagMap_read,map_smul,h_read,smul_smul]
 change ((hEig t:ℂ)⁻¹*(hEig t:ℂ)) • basis t=basis t-hProj (basis t)
 rw [hProj,diagMap_read]
 by_cases H:hEig t=0
 · simp [H]
 · have N:(hEig t:ℂ)≠0:=by exact_mod_cast H
   rw [inv_mul_cancel₀ N]
   simp [H]
theorem proj_h_zero:hOp*hProj=0:=by
 apply basis.ext
 intro t
 rw [Module.End.mul_apply,hProj,diagMap_read,map_smul,h_read,smul_smul]
 by_cases H:hEig t=0 <;>simp [H]
theorem h_zero_proj(v:Fock)(hv:hOp v=0):hProj v=v:=by
 have H: hOp v=((0:ℕ):ℂ) • v:=by simp [hv]
 simpa [hProj] using diag_eigen (fun n=>if n=0 then 1 else 0) v 0 H
theorem proj_support(v:Fock):hProj v=v ↔
 ∀t:Occupation,hEig t≠0→coordinate t v=0:=by
 constructor
 · intro h t ht
   have H:=congrArg (coordinate t) h
   rw [hProj,diagMap_coord,if_neg ht,zero_mul] at H
   exact H.symm
 · intro h
   apply basis.repr.injective
   ext t
   change coordinate t (hProj v)=coordinate t v
   rw [hProj,diagMap_coord]
   by_cases H:hEig t=0
   · simp [H]
   · simp [H,h t H]
#print axioms diagMap_coord
#print axioms diag_eigen
#print axioms diag_comm
#print axioms diag_preserves
#print axioms inv_identity
#print axioms proj_h_zero
#print axioms h_zero_proj
#print axioms proj_support
end AdS5CFT4.SUSY.Singleton.IndexDifferential
