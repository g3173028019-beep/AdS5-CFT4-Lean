import AdS5CFT4.Perturbative.QSCPhysicalQTransport

/-! Upper and lower Q amplitudes and jump identities in the antisymmetric gluing convention. See arXiv:1504.06640v3. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix
set_option backward.isDefEq.respectTransparency false

def downQ(r:Vec4)(C:Mat4):Vec4:= -(r ᵥ* C)
def upQ(p:Vec4)(C:Mat4):Vec4:= -(C⁻¹ *ᵥ p)

theorem actual_Q_pairing(p r:Vec4)(C:Mat4)(D:det C≠0):
    downQ r C⬝ᵥupQ p C=r⬝ᵥp:=by
  unfold downQ upQ
  rw [neg_dotProduct_neg,←dotProduct_mulVec,mulVec_mulVec,
    mul_nonsing_inv C (isUnit_iff_ne_zero.mpr D),one_mulVec]

theorem upQ_nonzero(p:Vec4)(C:Mat4)(D:det C≠0)(P:p≠0):upQ p C≠0:=by
  intro E
  have Y:=neg_eq_zero.mp E
  have Z:=congrArg (fun v:Vec4=>C*ᵥv) Y
  rw [mulVec_zero,mulVec_mulVec,mul_nonsing_inv C (isUnit_iff_ne_zero.mpr D),one_mulVec] at Z
  exact P Z

theorem skew_pairing(W:Mat4)(S:Wᵀ= -W)(x:Vec4):x⬝ᵥ(W*ᵥx)=0:=by
  have E:=dotProduct_transpose_mulVec W x x
  rw [S,neg_mulVec,dotProduct_neg] at E
  linear_combination -E/2

def Qwedge(q qt:Vec4):Mat4:=vecMulVec q qt-vecMulVec qt q

theorem physical_wedge_annihilates(q qt x:Vec4)(W:Mat4)(S:Wᵀ= -W)
    (Q:q⬝ᵥx=0)(T:W*ᵥx=qt):Qwedge q qt*ᵥx=0:=by
  have E:qt⬝ᵥx=0:=by rw [←T,dotProduct_comm,skew_pairing W S x]
  unfold Qwedge
  rw [sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,Q,E]
  simp

def omegaMean(W Wt:Mat4):Mat4:=(1/2:ℂ) • (W+Wt)
def alternateHalfDifference(W Wt:Mat4):Mat4:=(1/2:ℂ) • (W-Wt)

theorem regular_pairing(q qt x:Vec4)(W Wt:Mat4)(S:Wᵀ= -W)
    (Q:q⬝ᵥx=0)(T:W*ᵥx=qt)(J:Wt-W=Qwedge q qt):
    omegaMean W Wt*ᵥx=qt ∧ alternateHalfDifference W Wt*ᵥx=0:=by
  have A:=physical_wedge_annihilates q qt x W S Q T
  have K:Wt*ᵥx=W*ᵥx:=by
    rw [←J,sub_mulVec,sub_eq_zero] at A
    exact A
  unfold omegaMean alternateHalfDifference
  rw [smul_mulVec,add_mulVec,K,T,smul_mulVec,sub_mulVec,K,T,sub_self,smul_zero]
  constructor
  · ext i
    change (1/2:ℂ)*(qt i+qt i)=qt i
    ring
  · rfl

theorem actual_Omega_regular(p r:Vec4)(C W Wt:Mat4)(D:det C≠0)(Q:r⬝ᵥp=0)
    (S:Wᵀ= -W)(qt:Vec4)(T:W*ᵥupQ p C=qt)
    (J:Wt-W=Qwedge (downQ r C) qt):
    omegaMean W Wt*ᵥupQ p C=qt ∧ alternateHalfDifference W Wt*ᵥupQ p C=0:=by
  apply regular_pairing _ _ _ _ _ S _ T J
  rw [actual_Q_pairing p r C D,Q]

theorem half_difference_nonzero_test(p r:Vec4)(C W Wt:Mat4)(D:det C≠0)(Dw:det W≠0)
    (P:p≠0)(Q:r⬝ᵥp=0)(S:Wᵀ= -W)(qt:Vec4)(T:W*ᵥupQ p C=qt)
    (J:Wt-W=Qwedge (downQ r C) qt):
    alternateHalfDifference W Wt*ᵥupQ p C≠qt:=by
  rw [(actual_Omega_regular p r C W Wt D Q S qt T J).2]
  intro E
  have F:=congrArg (fun x:Vec4=>W⁻¹*ᵥx) E.symm
  rw [←T,mulVec_mulVec,nonsing_inv_mul W (isUnit_iff_ne_zero.mpr Dw),one_mulVec,mulVec_zero] at F
  exact upQ_nonzero p C D P F

#print axioms actual_Q_pairing
#print axioms actual_Omega_regular
#print axioms half_difference_nonzero_test
end AdS5CFT4.Perturbative.QSC.MixedQ
