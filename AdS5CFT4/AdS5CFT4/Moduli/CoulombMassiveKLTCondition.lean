import AdS5CFT4.Moduli.RootSpectrum
noncomputable section
open Matrix Finset
open scoped BigOperators
namespace AdS5CFT4.Moduli.CoulombMassiveKLT

theorem charge_spectral(u v w z:RealSix)(C:u+v+w+z=0):
    massSq (u+v)+massSq (u+w)+massSq (u+z)=massSq u+massSq v+massSq w+massSq z:=by
  unfold massSq
  simp only [←sum_add_distrib,Pi.add_apply]
  apply sum_congr rfl;intro i _
  have H:=congrFun C i
  simp only [Pi.add_apply,Pi.zero_apply] at H
  linear_combination 2*u i*H

theorem actual_root_conserve {N:ℕ}(x:Positions N)(a b c d:Fin N):
    displacement x a b+displacement x b c+displacement x c d+displacement x d a=0:=by
  funext i;simp [displacement,Pi.add_apply] <;>ring

theorem actual_adjacent {N:ℕ}(x:Positions N)(a b c:Fin N):
    displacement x a b+displacement x b c=displacement x a c:=by
  funext i;simp [displacement,Pi.add_apply] <;>ring

theorem actual_root_spectral {N:ℕ}(x:Positions N)(a b c d:Fin N):
    massSq (displacement x a c)+massSq (displacement x a b+displacement x c d)+massSq (displacement x d b)=
      massSq (displacement x a b)+massSq (displacement x b c)+massSq (displacement x c d)+massSq (displacement x d a):=by
  have E:=charge_spectral _ _ _ _ (actual_root_conserve x a b c d)
  rw [actual_adjacent x a b c,add_comm (displacement x a b) (displacement x d a),actual_adjacent x d a b] at E
  exact E

def lorSq(p:Fin 4→ℝ):ℝ:= -(p 0)^2+(p 1)^2+(p 2)^2+(p 3)^2

theorem actual_Mandelstam(p q r s:Fin 4→ℝ)(C:p+q+r+s=0):
    lorSq (p+q)+lorSq (p+r)+lorSq (p+s)=lorSq p+lorSq q+lorSq r+lorSq s:=by
  have A:=congrFun C 0;have B:=congrFun C 1;have D:=congrFun C 2;have E:=congrFun C 3
  simp only [Pi.add_apply,Pi.zero_apply] at A B D E
  unfold lorSq;simp only [Pi.add_apply]
  linear_combination -2*p 0*A+2*p 1*B+2*p 2*D+2*p 3*E

def shifted(p q:Fin 4→ℝ)(u v:RealSix):ℝ:=lorSq (p+q)+massSq (u+v)
theorem actual_den_sum(p q r s:Fin 4→ℝ)(u v w z:RealSix)
    (CP:p+q+r+s=0)(CK:u+v+w+z=0)
    (A:lorSq p+massSq u=0)(B:lorSq q+massSq v=0)(D:lorSq r+massSq w=0)(E:lorSq s+massSq z=0):
    shifted p q u v+shifted p r u w+shifted p s u z=0:=by
  unfold shifted
  linarith [actual_Mandelstam p q r s CP,charge_spectral u v w z CK]

def biadj(s u t:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1/s+1/t,-1/t;-1/t,1/u+1/t]

theorem actual_determinant {s u t:ℝ}(S:s≠0)(U:u≠0)(T:t≠0):(biadj s u t).det=(s+u+t)/(s*u*t):=by
  rw [biadj,Matrix.det_fin_two_of];field_simp [S,U,T] <;>ring

theorem actual_spectral_rank {s u t:ℝ}(S:s≠0)(U:u≠0)(T:t≠0):
    (biadj s u t).det=0↔s+u+t=0:=by
  rw [actual_determinant S U T,div_eq_zero_iff]
  simp [S,U,T]

theorem actual_rank_one {s u t:ℝ}(S:s≠0)(U:u≠0)(T:t≠0)(D:s+u+t=0):
    biadj s u t=(-(1/(s*u*t))) • Matrix.vecMulVec ![u,s] ![u,s]:=by
  have E:t= -s-u:=by linarith
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [biadj,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [S,U,T] <;>try rw [E] <;>ring

theorem actual_nonzero {s u t:ℝ}(T:t≠0):biadj s u t≠0:=by
  intro Z
  have H:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℝ=>M 0 1) Z
  simp [biadj,T] at H

theorem actual_null {s u t:ℝ}(S:s≠0)(U:u≠0)(T:t≠0)(D:s+u+t=0):
    (biadj s u t).mulVec ![-s,u]=0:=by
  have E:t= -s-u:=by linarith
  funext i;fin_cases i <;>norm_num [biadj,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    field_simp [S,U,T] <;>try rw [E] <;>ring

theorem physical_BCJ {s u t nS nU nT:ℝ}(S:s≠0)(U:u≠0)(T:t≠0)(D:s+u+t=0)(J:nS+nU+nT=0):
    s*(nS/s-nT/t)=u*(-nU/u+nT/t):=by
  have E:t= -s-u:=by linarith
  have N:nU= -nS-nT:=by linarith
  rw [N]
  field_simp [S,U,T]
  rw [E]
  ring

theorem actual_reduced_KLT {s u t A B:ℝ}(U:u≠0)(H:s*A=u*B):
    -(s*t/u)*A^2=-t*A*B:=by
  have E:B=s*A/u:=(eq_div_iff U).2 (by rw [H];ring)
  rw [E];ring

theorem generalized_shift(s u t a b c x:ℝ)(D:s+u+t=0):
    (a+s*x)+(b+u*x)+(c+t*x)=a+b+c:=by linear_combination x*D
#print axioms actual_root_spectral
#print axioms actual_den_sum
#print axioms actual_determinant
#print axioms actual_rank_one
#print axioms actual_nonzero
#print axioms actual_null
#print axioms physical_BCJ
#print axioms actual_reduced_KLT
end AdS5CFT4.Moduli.CoulombMassiveKLT
