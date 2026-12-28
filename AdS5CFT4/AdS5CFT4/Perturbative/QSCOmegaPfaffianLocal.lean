import AdS5CFT4.Perturbative.QSCOmegaPhysicalPair

/-! The nonlinear Qω Pfaffian is not the separate Pμ Pfaffian.
Compute its quadratic variation under the actual decomposable
Q wedge discontinuity, using the physical mixed Q contraction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex
set_option backward.isDefEq.respectTransparency false

def omegaPf(W:Mat4):ℂ :=
  W 0 1*W 2 3-W 0 2*W 1 3+W 0 3*W 1 2

def omegaPol(W F:Mat4):ℂ :=
  W 0 1*F 2 3+F 0 1*W 2 3-W 0 2*F 1 3-F 0 2*W 1 3+
    W 0 3*F 1 2+F 0 3*W 1 2

theorem omega_pf_add(W F:Mat4):
    omegaPf (W+F)=omegaPf W+omegaPol W F+omegaPf F:=by
  simp [omegaPf,omegaPol]
  ring

theorem omega_pf_wedge(q v:Vec4):omegaPf (Qwedge q v)=0:=by
  simp [omegaPf,Qwedge,vecMulVec]
  ring

theorem omega_pol_wedge_gluing(W:Mat4)(S:Wᵀ= -W)(q x:Vec4):
    omegaPol W (Qwedge q (W*ᵥx))= -omegaPf W*(q⬝ᵥx):=by
  have D(i:Fin 4):W i i=0:=by
    have E:=congrArg (fun X:Mat4=>X i i) S
    change W i i= -W i i at E
    linear_combination E/2
  have A(i j:Fin 4):W j i= -W i j:=by
    exact congrArg (fun X:Mat4=>X i j) S
  simp [omegaPol,Qwedge,vecMulVec,Matrix.mulVec,dotProduct,Fin.sum_univ_four,D,A 0 1,A 0 2,A 0 3,A 1 2,A 1 3,A 2 3,omegaPf]
  ring

theorem physical_Pf_jump(p r:Vec4)(C W Wt:Mat4)(D:det C≠0)(Q:r⬝ᵥp=0)
    (S:Wᵀ= -W)(qt:Vec4)(T:W*ᵥupQ p C=qt)
    (J:Wt-W=Qwedge (downQ r C) qt):
    omegaPf Wt=omegaPf W:=by
  have K:Wt=W+Qwedge (downQ r C) qt:=by
    rw [←J]
    abel
  rw [K,omega_pf_add,omega_pf_wedge,←T,omega_pol_wedge_gluing W S,
    actual_Q_pairing p r C D,Q]
  simp

#print axioms physical_Pf_jump
end AdS5CFT4.Perturbative.QSC.MixedQ
