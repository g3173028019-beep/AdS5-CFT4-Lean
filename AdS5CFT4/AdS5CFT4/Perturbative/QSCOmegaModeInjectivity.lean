import AdS5CFT4.Perturbative.QSCCutFullIndependence

/-! The actual five-coordinate left-right constant ω mode acts
faithfully on the true cut χQ. Its injectivity follows from genuine
four-function analytic independence, not a fitted sample rank. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set
open scoped ComplexConjugate BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev OmegaCoeff:=Fin 5→ℂ
def omegaMode(c:OmegaCoeff):Mat4:=
  AdS5CFT4.Perturbative.QSC.matrix ⟨c 0,c 1,c 2,c 3,c 4⟩
def omegaModeAction(c:OmegaCoeff)(q:Vec4):Vec4:=omegaMode c*ᵥchiAction q
def omegaBasis(j:Fin 5):OmegaCoeff:=Pi.single j 1
def omegaModeColumn(q:Vec4)(j:Fin 5):Vec4:=omegaModeAction (omegaBasis j) q

theorem omega_mode_left_right(c:OmegaCoeff):omegaLeftRight (omegaMode c):=by
  constructor
  · ext i j
    fin_cases i <;>fin_cases j <;>simp [omegaMode,AdS5CFT4.Perturbative.QSC.matrix]
  · rfl

theorem omega_mode_coordinates(W:Mat4)(H:omegaLeftRight W):
    omegaMode ![W 0 1,W 0 2,W 0 3,W 1 3,W 2 3]=W:=
  omega_left_right_actual_mu W H

theorem omega_mode_injective:Function.Injective omegaMode:=by
  intro c d H
  funext i
  fin_cases i
  · exact congrArg (fun W:Mat4=>W 0 1) H
  · exact congrArg (fun W:Mat4=>W 0 2) H
  · exact congrArg (fun W:Mat4=>W 0 3) H
  · exact congrArg (fun W:Mat4=>W 1 3) H
  · exact congrArg (fun W:Mat4=>W 2 3) H

theorem omega_mode_zero:omegaMode 0=0:=by
  ext i j
  fin_cases i <;>fin_cases j <;>simp [omegaMode,AdS5CFT4.Perturbative.QSC.matrix]

theorem omega_modeAction_expansion(c:OmegaCoeff)(q:Vec4)(i:Fin 4):
    omegaModeAction c q i=∑j:Fin 5,c j*omegaModeColumn q j i:=by
  fin_cases i <;>simp [omegaModeAction,omegaModeColumn,omegaBasis,omegaMode,
    AdS5CFT4.Perturbative.QSC.matrix,chiAction,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
    Fin.sum_univ_succ,Pi.single_apply] <;>ring

theorem omega_mode_action_kernel(q:ℝ→Vec4)(a b:ℝ)(I:CutIndependent q a b)(c:OmegaCoeff)
    (H:∀t∈Ioo a b,omegaModeAction c (q t)=0):c=0:=by
  let M:=omegaMode c*physicalChi
  have E:M=0:=by
    ext i j
    have K:∀t∈Ioo a b,(∑k:Fin 4,M i k*q t k)=0:=by
      intro t T
      have J:=H t T
      rw [omegaModeAction,chiAction_matrix,mulVec_mulVec] at J
      exact congrFun J i
    have A:=I (fun k=>M i k) K
    exact congrFun A j
  have B:=congrArg (fun A:Mat4=>A*physicalChi) E
  change omegaMode c*physicalChi*physicalChi=0*physicalChi at B
  rw [Matrix.mul_assoc,chi_square_exact,mul_neg,mul_one,zero_mul,neg_eq_zero] at B
  exact omega_mode_injective (B.trans omega_mode_zero.symm)

theorem omega_mode_column_cont(q:ℝ→Vec4)(a b:ℝ)
    (C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))(i:Fin 4)(j:Fin 5):
    ContinuousOn (fun t=>omegaModeColumn (q t) j i) (Icc a b):=by
  have K(k:Fin 4):ContinuousOn (fun t=>chiAction (q t) k) (Icc a b):=by
    fin_cases k
    · exact (C 3).neg
    · exact C 2
    · exact (C 1).neg
    · exact C 0
  unfold omegaModeColumn omegaModeAction
  change ContinuousOn (fun t=>∑k:Fin 4,omegaMode (omegaBasis j) i k*chiAction (q t) k) (Icc a b)
  simp only [Fin.sum_univ_four]
  exact (((K 0).const_mul _ |>.add ((K 1).const_mul _)).add ((K 2).const_mul _)).add ((K 3).const_mul _)

theorem omega_mode_action_cont(q:ℝ→Vec4)(a b:ℝ)
    (C:∀i,ContinuousOn (fun t=>q t i) (Icc a b))(c:OmegaCoeff)(i:Fin 4):
    ContinuousOn (fun t=>omegaModeAction c (q t) i) (Icc a b):=by
  have K(k:Fin 4):ContinuousOn (fun t=>chiAction (q t) k) (Icc a b):=by
    fin_cases k
    · exact (C 3).neg
    · exact C 2
    · exact (C 1).neg
    · exact C 0
  unfold omegaModeAction
  change ContinuousOn (fun t=>∑k:Fin 4,omegaMode c i k*chiAction (q t) k) (Icc a b)
  simp only [Fin.sum_univ_four]
  exact (((K 0).const_mul _ |>.add ((K 1).const_mul _)).add ((K 2).const_mul _)).add ((K 3).const_mul _)


#print axioms omega_mode_action_kernel
#print axioms omega_modeAction_expansion
end AdS5CFT4.Perturbative.QSC.MixedQ
