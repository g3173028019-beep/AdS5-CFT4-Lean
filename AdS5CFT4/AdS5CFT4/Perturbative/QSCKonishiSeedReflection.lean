import AdS5CFT4.Perturbative.QSCUpperReflection

/-! Exact reflection of the physical finite seed in the
actual charge-power convention. The row sign combines
the P-field real/imaginary sign and its integer
R charge parity; the column phase is determined by
the physical h_i exponent, not fitted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Filter
open scoped ComplexConjugate Matrix.Norms.Operator Topology
set_option backward.isDefEq.respectTransparency false

def rowFlip(s:Vec4):Vec4:=fun a=>s a*mParity a

def colFlip(d:ℝ):Vec4:=fun i=> -physPhase (kinH d i)

def conjMat(Q:Mat4):Mat4:=fun a i=>conj (Q a i)

theorem conjMat_cont:Continuous conjMat:=
  continuous_pi (fun a=>continuous_pi (fun i=>Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply a))))

theorem conjMat_mul(A B:Mat4):conjMat (A*B)=conjMat A*conjMat B:=by
  ext a b
  simp [conjMat,Matrix.mul_apply]

theorem conjMat_one:conjMat (1:Mat4)=1:=by
  ext a b
  by_cases E:a=b <;>simp [conjMat,Matrix.one_apply,E]

theorem rowFlip_square(s:Vec4)(S:RowSigns s)(a:Fin 4):rowFlip s a*rowFlip s a=1:=by
  have P:mParity a*mParity a=1:=by fin_cases a <;>norm_num [mParity]
  unfold rowFlip
  rw [show s a*mParity a*(s a*mParity a)=(s a*s a)*(mParity a*mParity a) by ring,(S a).2,P,one_mul]

theorem diag_rowFlip_square(s:Vec4)(S:RowSigns s):
    diagonal (rowFlip s)*diagonal (rowFlip s)=1:=by
  rw [diagonal_mul_diagonal]
  congr 1
  funext a
  exact rowFlip_square s S a

theorem seed_reduced_reflect {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(s:Vec4)
    (Sign:RowSigns s)(R:∀i,Reality (-s) (S.colSeeds i).B)(w:ℂ)(a i:Fin 4):
    S.matrix (upperFlip w) a i= -s a*conj (S.matrix w a i):=by
  have E:=congrFun ((S.colSeeds i).analytic.1 (conj w)) a
  change S.matrix (upperFlip w) a i=S.matrix (conj w) a i at E
  rw [E]
  have J:=congrArg conj (R i w a)
  change conj (conj (S.matrix (conj w) a i))=conj (-s a*S.matrix w a i) at J
  simpa only [conj_conj,map_mul,map_neg,(Sign a).1] using J

theorem seed_full_reflect {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(s:Vec4)
    (Sign:RowSigns s)(R:∀i,Reality (-s) (S.colSeeds i).B)(z:ℂ)(Z:0<z.im):
    S.full (upperFlip z)=diagonal (rowFlip s)*conjMat (S.full z)*diagonal (colFlip d):=by
  ext a i
  rw [mul_diagonal,diagonal_mul,S.full_entry _ (upperFlip_ne z (upper_nonzero z Z))]
  unfold conjMat
  rw [S.full_entry _ (upper_nonzero z Z),map_mul,←upperFlip_inv,seed_reduced_reflect S s Sign R,
    upperFlip_cpow z _ Z (by rw [map_sub,kin_real_h,kin_real_m]),phase_sub_charge]
  unfold rowFlip colFlip
  ring

#print axioms seed_reduced_reflect
#print axioms seed_full_reflect
end AdS5CFT4.Perturbative.QSC.MixedQ
