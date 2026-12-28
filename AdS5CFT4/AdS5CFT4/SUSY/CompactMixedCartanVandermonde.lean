import AdS5CFT4.SUSY.CompactMixedFullCartanRead
import AdS5CFT4.SUSY.FermionicTraceTopCoefficient
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Determinant
/-! The exact top exterior readout of the augmented set of centered
power directions is the ordinary Vandermonde determinant. The
unphysical auxiliary first (center) vector is used only as a reader;
all remaining odd traces are physical SU(N) letters. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
open FermionicTracePolarization
set_option backward.isDefEq.respectTransparency false

lemma topCoeff_ιMulti_det(N:ℕ)(v:Fin N→Fin N→ℂ):
    topCoeff N (ExteriorAlgebra.ιMulti ℂ N v)=(Matrix.of v).det:=by
  let F:((Fin N→ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ):=
    (topCoeff N).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ N)
  have E:=F.eq_smul_basis_det (Pi.basisFun ℂ (Fin N))
  have K:F (Pi.basisFun ℂ (Fin N))=1:=by
    change topCoeff N (ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)))=1
    have A:(⇑(Pi.basisFun ℂ (Fin N)):Fin N→Fin N→ℂ)=eVec N:=by
      funext i;exact Pi.basisFun_apply ℂ (Fin N) i
    rw [A];exact top_read N
  rw [K,one_smul] at E
  have H:=congrArg (fun f:((Fin N→ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ)=>f v) E
  simpa only [F,LinearMap.compAlternatingMap_apply,Pi.basisFun_det_apply] using H

def augPower{N:ℕ}[NeZero N](d:Fin N→ℂ)(i:Fin N):Fin N→ℂ:=
  if i=0 then fun _=>1 else tracePowerVec d i.val

theorem actual_augmented_power_det{N:ℕ}[NeZero N](d:Fin N→ℂ):
    (Matrix.of (augPower d)).det=(Matrix.vandermonde (centerVec d)).det:=by
  have E:(Matrix.of (augPower d)).det=((Matrix.vandermonde (centerVec d))ᵀ).det:=by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i=>if i=0 then 0 else -meanVec (fun j=>centerVec d j^i.val)) 0 (by simp)
    intro i j
    by_cases H:i=0
    · subst i;simp [augPower,Matrix.vandermonde_apply]
    · simp [augPower,H,tracePowerVec,centerVec,sub_eq_add_neg,Matrix.vandermonde_apply]
  simpa only [Matrix.det_transpose] using E

theorem actual_augmented_power_nonzero{N:ℕ}[NeZero N](d:Fin N→ℂ)(hd:Function.Injective d):
    ExteriorAlgebra.ιMulti ℂ N (augPower d)≠0:=by
  intro E
  have H:=congrArg (topCoeff N) E
  rw [topCoeff_ιMulti_det,map_zero,actual_augmented_power_det] at H
  apply Matrix.det_vandermonde_ne_zero_iff.mpr _ H
  intro i j h
  apply hd
  exact sub_left_inj.mp h

#print axioms topCoeff_ιMulti_det
#print axioms actual_augmented_power_det
#print axioms actual_augmented_power_nonzero
end AdS5CFT4.SUSY.CompactMixed
