import AdS5CFT4.Perturbative.QSCPhysicalChargeReadout

/-! Exact inhomogeneous linear solve for the actual
large-u coefficient corrections. The new coefficient
is controlled by (h_i−n)I−M, where M is the genuine
physical rank-one exponent matrix. Resonances are
excluded by the physical exponent differences, not
by assuming an abstract invertible recurrence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex BigOperators
set_option backward.isDefEq.respectTransparency false

def coeffOperator(m A R:Vec4)(z:ℂ):Mat4:=Matrix.scalar (Fin 4) z-exponentMatrix m A R

theorem coeffOperator_apply(m A R:Vec4)(z:ℂ)(v:Vec4)(a:Fin 4):
    (coeffOperator m A R z*ᵥv) a=
      (z-m a)*v a-I*A a*(∑b:Fin 4,R b*v b):=by
  change ((diagonal (fun _:Fin 4=>z)-(diagonal m+vecMulVec (fun i=>I*A i) R))*ᵥv) a=_
  rw [sub_mulVec,add_mulVec,Pi.sub_apply,Pi.add_apply,mulVec_diagonal,mulVec_diagonal,vecMulVec_mulVec]
  simp only [Pi.smul_apply,op_smul_eq_mul,dotProduct]

  ring

theorem coeffOperator_det(m h A R:Vec4)(C:Mat4)(N:det C≠0)
    (E:exponentMatrix m A R*C=C*diagonal h)(z:ℂ)(Z:∀i,z≠h i):
    det (coeffOperator m A R z)≠0:=by
  have P:=charpoly_eq_of_mul_eq_mul N E
  have H:det (coeffOperator m A R z)=(exponentMatrix m A R).charpoly.eval z:=by rw [eval_charpoly,coeffOperator]
  rw [H,P,charpoly_diagonal]
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (Z i))

theorem coeffOperator_solve(m h A R:Vec4)(C:Mat4)(N:det C≠0)
    (E:exponentMatrix m A R*C=C*diagonal h)(z:ℂ)(Z:∀i,z≠h i)(b:Vec4):
    ∃v:Vec4,coeffOperator m A R z*ᵥv=b:=by
  let T:=coeffOperator m A R z
  refine ⟨T⁻¹*ᵥb,?_⟩
  change T*ᵥ(T⁻¹*ᵥb)=b
  rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (coeffOperator_det m h A R C N E z Z)),one_mulVec]

#print axioms coeffOperator_apply
#print axioms coeffOperator_solve
end AdS5CFT4.Perturbative.QSC.MixedQ
