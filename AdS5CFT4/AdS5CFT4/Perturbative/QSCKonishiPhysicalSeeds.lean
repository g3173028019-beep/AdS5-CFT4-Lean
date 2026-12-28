import AdS5CFT4.Perturbative.QSCKonishiLeadingBasis
import AdS5CFT4.Perturbative.QSCAsymptoticEvenRecursion

/-! All four physical finite-spin Konishi mixed columns
are obtained from the same normalized P data. For every
finite order they have true analytic residual factors
and the explicit common nondegenerate leading basis,
without assuming any mixed-Q solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
set_option backward.isDefEq.respectTransparency false

theorem kin_col_homogeneous(A R:Vec4)(d:ℝ)(D:4<d)(E:d<5)
    (P:∀a,A a*R a=kinProducts d a)(i:Fin 4):
    coeffOperator kinM A R (kinH d i)*ᵥ(kinLeading A d).col i=0:=by
  have H:=leading_cols_eigen kinM (kinH d) A R (kinLeading A d)
    (kin_leading_matrix A R d D E P) i
  change exponentMatrix kinM A R*ᵥ(kinLeading A d).col i=(kinH d i) • (kinLeading A d).col i at H
  ext a
  unfold coeffOperator
  rw [sub_mulVec,H,Pi.sub_apply]
  change (diagonal (fun _:Fin 4=>kinH d i)*ᵥ(kinLeading A d).col i) a-((kinH d i) • (kinLeading A d).col i) a=0
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul,sub_self]

theorem kin_column_seeds(p r:ℂ→Vec4)(d:ℝ)(D:4<d)(E:d<5)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(H:∀a,p 0 a*r 0 a=kinProducts d a)(t:ℕ)(i:Fin 4):
    Nonempty (ColumnSeed p r kinM (kinH d i) ((kinLeading (p 0) d).col i) (t+1)):=
  seed_arbitrary_orders p r kinM (kinH d) (kinLeading (p 0) d) (kinH d i)
    ((kinLeading (p 0) d).col i) P R (kin_leading_det _ _ d D E H)
    (kin_leading_matrix _ _ d D E H) (kin_col_homogeneous _ _ d D E H i)
    (fun k K j=>kinH_even_nonresonant d D E k K i j) t

structure KinMatrixSeed(p r:ℂ→Vec4)(d:ℝ)(k:ℕ) where
  colSeeds:∀i:Fin 4,ColumnSeed p r kinM (kinH d i) ((kinLeading (p 0) d).col i) k

def KinMatrixSeed.matrix {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(w:ℂ):Mat4:=
  fun a i=>(S.colSeeds i).B w a

def KinMatrixSeed.residual {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)(w:ℂ):Mat4:=
  fun a i=>(S.colSeeds i).rem w a

theorem KinMatrixSeed.leading {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k):
    S.matrix 0=kinLeading (p 0) d:=by
  ext a i
  exact congrFun (S.colSeeds i).atZero a

theorem KinMatrixSeed.matrix_analytic {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (a i:Fin 4):AnalyticAt ℂ (fun w=>S.matrix w a i) 0:=(S.colSeeds i).analytic.2 a

theorem KinMatrixSeed.residue_analytic {p r:ℂ→Vec4}{d:ℝ}{k:ℕ}(S:KinMatrixSeed p r d k)
    (a i:Fin 4):AnalyticAt ℂ (fun w=>S.residual w a i) 0:=(S.colSeeds i).regular.2 a

theorem kin_matrix_seeds(p r:ℂ→Vec4)(d:ℝ)(D:4<d)(E:d<5)
    (P:EvenAnalytic p)(R:EvenAnalytic r)(H:∀a,p 0 a*r 0 a=kinProducts d a)(t:ℕ):
    Nonempty (KinMatrixSeed p r d (t+1)):=by
  classical
  exact ⟨⟨fun i=>Classical.choice (kin_column_seeds p r d D E P R H t i)⟩⟩

#print axioms kin_column_seeds
#print axioms kin_matrix_seeds
end AdS5CFT4.Perturbative.QSC.MixedQ
