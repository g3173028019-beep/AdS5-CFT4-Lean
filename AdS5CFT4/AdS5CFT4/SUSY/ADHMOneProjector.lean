import AdS5CFT4.SUSY.ADHMOneDelta
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! The actual rank-N Hermitian projector in the charge-one
undeformed ADHM construction, on the stable moment locus.
No assumption of a complete global gauge frame or ASD
curvature identity is made here. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.ADHMOne
variable {N:ℕ}

def deltaLeft(d:Data N)(x y:ℂ):Matrix (Fin 2) (Ambient N) ℂ:=
 (gramRadius d x y:ℂ)⁻¹ • (delta d x y)ᴴ
def deltaProj(d:Data N)(x y:ℂ):Matrix (Ambient N) (Ambient N) ℂ:=
 1-delta d x y*deltaLeft d x y

lemma radius_ne(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 (gramRadius d x y:ℂ)≠0:=by
 exact_mod_cast (stable_gram d x y st c r).1.ne'

theorem inverse_on_columns(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 deltaLeft d x y*delta d x y=1:=by
 have pos:=radius_ne d x y st c r
 rw [deltaLeft,Matrix.smul_mul,(stable_gram d x y st c r).2,smul_smul,inv_mul_cancel₀ pos,one_smul]

lemma column_projector_sq(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 (delta d x y*deltaLeft d x y)^2=delta d x y*deltaLeft d x y:=by
 rw [pow_two,Matrix.mul_assoc (delta d x y),←Matrix.mul_assoc (deltaLeft d x y),inverse_on_columns d x y st c r,Matrix.one_mul]

theorem actual_projector(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 (deltaProj d x y)^2=deltaProj d x y ∧ (deltaProj d x y)ᴴ=deltaProj d x y:=by
 constructor
 · unfold deltaProj
   have h:=column_projector_sq d x y st c r
   rw [pow_two,sub_mul,mul_sub,mul_sub,one_mul,mul_one,←pow_two,h]
   simp
 · unfold deltaProj deltaLeft
   rw [Matrix.mul_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
     Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
   congr 2
   simp [Complex.star_def]

theorem actual_annihilation(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 (delta d x y)ᴴ*deltaProj d x y=0:=by
 rw [deltaProj,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,(stable_gram d x y st c r).2,
   Matrix.smul_mul,Matrix.one_mul,deltaLeft,smul_smul,mul_inv_cancel₀ (radius_ne d x y st c r),one_smul,sub_self]

theorem projector_fixed(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d)
 (v:Ambient N→ℂ):deltaProj d x y *ᵥ v=v ↔(delta d x y)ᴴ *ᵥ v=0:=by
 constructor
 · intro h
   rw [←h,Matrix.mulVec_mulVec,actual_annihilation d x y st c r,Matrix.zero_mulVec]
 · intro h
   rw [deltaProj,Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,deltaLeft,
     Matrix.smul_mulVec,h,smul_zero,Matrix.mulVec_zero,sub_zero]

lemma true_surjective(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 Function.Surjective ((delta d x y)ᴴ).mulVecLin:=by
 intro v
 refine ⟨((gramRadius d x y:ℂ)⁻¹ • delta d x y) *ᵥ v,?_⟩
 change (delta d x y)ᴴ *ᵥ _=v
 rw [Matrix.mulVec_mulVec,Matrix.mul_smul,(stable_gram d x y st c r).2,
   smul_smul,inv_mul_cancel₀ (radius_ne d x y st c r),one_smul,Matrix.one_mulVec]

theorem actual_kernel_rank(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 Module.finrank ℂ (LinearMap.ker ((delta d x y)ᴴ).mulVecLin)=N:=by
 have R:=LinearMap.range_eq_top.mpr (true_surjective d x y st c r)
 have H:=LinearMap.finrank_range_add_finrank_ker ((delta d x y)ᴴ).mulVecLin
 change Module.finrank ℂ (LinearMap.range ((delta d x y)ᴴ).mulVecLin) +
   Module.finrank ℂ (LinearMap.ker ((delta d x y)ᴴ).mulVecLin)=Module.finrank ℂ (Ambient N→ℂ) at H
 have h2:Module.finrank ℂ (Fin 2→ℂ)=2:=by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
 have hN:Module.finrank ℂ (Ambient N→ℂ)=N+2:=by
  rw [Module.finrank_fintype_fun_eq_card]
  simp [Ambient]
 rw [R,finrank_top,h2,hN] at H
 omega
#print axioms inverse_on_columns
#print axioms actual_projector
#print axioms actual_annihilation
#print axioms projector_fixed
#print axioms actual_kernel_rank
end AdS5CFT4.SUSY.ADHMOne
