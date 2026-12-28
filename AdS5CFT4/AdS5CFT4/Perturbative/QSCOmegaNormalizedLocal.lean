import AdS5CFT4.Perturbative.QSCRealIntegerPacketNormalized
import AdS5CFT4.Perturbative.QSCOmegaAnalyticPfPhysical

/-! Actual left-right-normalized Qω finite-coordinate algebra.
With χ-raising, first physical gluing forces equality of the
03 and 12 source components. Unit Pf + the corresponding matrix
equality then gives the actual inverse ω^{ij}= (χ ω χ)^{ij},
hence the second physical Q gluing relation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

def omegaLeftRight(W:Mat4):Prop:=Wᵀ= -W∧W 0 3=W 1 2

theorem normalized_wedge_equal(q qt:Vec4)(W:Mat4)(S:Wᵀ= -W)(G:W*ᵥchiAction q=qt):
    Qwedge q qt 0 3=Qwedge q qt 1 2:=by
  have H:=skew_pairing W S (chiAction q)
  rw [G] at H
  simp [Qwedge,vecMulVec,chiAction,dotProduct,Fin.sum_univ_four] at *
  linear_combination H

theorem omega_left_right_actual_mu(W:Mat4)(H:omegaLeftRight W):
    AdS5CFT4.Perturbative.QSC.matrix
      ⟨W 0 1,W 0 2,W 0 3,W 1 3,W 2 3⟩=W:=by
  have A(i j:Fin 4):W j i= -W i j:=congrArg (fun M:Mat4=>M i j) H.1
  have D(i:Fin 4):W i i=0:=by
    linear_combination A i i/2
  ext i j
  fin_cases i <;>fin_cases j <;>simp [AdS5CFT4.Perturbative.QSC.matrix,D,H.2,
    A 0 1,A 0 2,A 0 3,A 1 2,A 1 3,A 2 3]

theorem omega_left_right_square(W:Mat4)(H:omegaLeftRight W):
    (W*physicalChi)*(W*physicalChi)=omegaPf W • (1:Mat4):=by
  let m:AdS5CFT4.Perturbative.QSC.Mu:=⟨W 0 1,W 0 2,W 0 3,W 1 3,W 2 3⟩
  have E:AdS5CFT4.Perturbative.QSC.matrix m=W:=omega_left_right_actual_mu W H
  have P:AdS5CFT4.Perturbative.QSC.pf m=omegaPf W:=by
    unfold m AdS5CFT4.Perturbative.QSC.pf omegaPf
    rw [←H.2]
    ring
  have J:=AdS5CFT4.Perturbative.QSC.chi_square m
  rw [E,P] at J
  exact J

theorem omega_left_right_inverse(W:Mat4)(H:omegaLeftRight W)(P:omegaPf W=1):
    W⁻¹=physicalChi*W*physicalChi:=by
  apply inv_eq_right_inv
  calc
    _=(W*physicalChi)*(W*physicalChi):=by noncomm_ring
    _=1:=by rw [omega_left_right_square W H,P,one_smul]

theorem normalized_second_Q_gluing(q qt:Vec4)(W:Mat4)(H:omegaLeftRight W)(P:omegaPf W=1)
    (G:W*ᵥchiAction q=qt):
    W⁻¹*ᵥq=chiAction qt:=by
  rw [omega_left_right_inverse W H P,chiAction_matrix,←G,chiAction_matrix]
  simp only [mulVec_mulVec]
  rw [Matrix.mul_assoc]

theorem normalized_bank_wedge_null(q qt:Vec4)(W:Mat4)(S:Wᵀ= -W)(G:W*ᵥchiAction q=qt):
    Qwedge q qt*ᵥchiAction q=0:=by
  apply physical_wedge_annihilates q qt (chiAction q) W S _ G
  rw [dotProduct_comm]
  exact chiAction_null q

theorem normalized_bank_Pf(q qt:Vec4)(W:Mat4)(S:Wᵀ= -W)(G:W*ᵥchiAction q=qt)(c:ℂ):
    omegaPf (W+c • Qwedge q qt)=omegaPf W:=by
  rw [omega_pf_add,omega_pol_smul,omega_pf_smul,omega_pf_wedge,←G,
    omega_pol_wedge_gluing W S,dotProduct_comm,chiAction_null]
  simp

#print axioms normalized_wedge_equal
#print axioms normalized_second_Q_gluing
#print axioms normalized_bank_Pf
end AdS5CFT4.Perturbative.QSC.MixedQ
