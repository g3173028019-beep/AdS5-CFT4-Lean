import AdS5CFT4.Protected.IIBThreeFormHarmonicEigen
import AdS5CFT4.Moduli.D3FluxChart
/-! A genuine nonzero complex S5 internal symmetric tensor seed.
Choose two mutually orthogonal null complex Cartesian vectors in
the four non-projection coordinates. Their antisymmetric
rotation has K²=0 and its physical round-sphere Killing
covector is omega=4 D⁻² Ky. The rank-one tensor omega⊗omega
will be a genuine lowest TT harmonic, rather than the scalar
trace or external metric shear. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR

def a(i:Idx):ℂ:=if i=0 then 1 else if i=1 then I else 0
def b(i:Idx):ℂ:=if i=2 then 1 else if i=3 then I else 0
def otherNum(y:Chart):ℂ:=zc 2 y+I*zc 3 y
def skew(i j:Idx):ℂ:=b i*a j-a i*b j
def rot(i:Idx)(y:Chart):ℂ:=b i*numerator y-a i*otherNum y

lemma skew_swap(i j:Idx):skew i j= -skew j i:=by unfold skew;ring
lemma skew_diag(i:Idx):skew i i=0:=by unfold skew;ring
lemma skew_coord(i:Idx)(y:Chart):(∑j:Idx,zc j y*skew i j)=rot i y:=by
 fin_cases i <;>norm_num [rot,skew,a,b,numerator,otherNum,Fin.sum_univ_five] <;>ring_nf <;>simp [I_sq] <;>ring
lemma rot_tangent(y:Chart):(∑j:Idx,zc j y*rot j y)=0:=by
 norm_num [rot,a,b,numerator,otherNum,Fin.sum_univ_five]
 ring
lemma rot_null(y:Chart):(∑j:Idx,rot j y*rot j y)=0:=by
 norm_num [rot,a,b,numerator,otherNum,Fin.sum_univ_five] <;>ring_nf <;>simp [I_sq] <;>ring
lemma skew_rot(i:Idx)(y:Chart):(∑j:Idx,skew i j*rot j y)=0:=by
 fin_cases i <;>norm_num [rot,skew,a,b,numerator,otherNum,Fin.sum_univ_five] <;> ring_nf <;>simp [I_sq] <;>ring
lemma skew_skew(i k:Idx):(∑j:Idx,skew i j*skew k j)=0:=by
 fin_cases i <;>fin_cases k <;>norm_num [skew,a,b,Fin.sum_univ_five,I_sq]

lemma other_smooth(y:Chart):DifferentiableAt ℝ otherNum y:=by
 unfold otherNum;exact (smooth_zc 2 y).add ((smooth_zc 3 y).const_mul I)
lemma other_pd(y:Chart)(i:Idx):partDeriv otherNum y i=b i:=by
 unfold otherNum
 rw [pd_add _ _ _ _ (smooth_zc 2 y) ((smooth_zc 3 y).const_mul I),
   pd_const _ _ _ _ (smooth_zc 3 y),pd_zc,pd_zc]
 fin_cases i <;>norm_num [b]
lemma rot_smooth(i:Idx)(y:Chart):DifferentiableAt ℝ (rot i) y:=by
 unfold rot
 exact ((smooth_num y).const_mul _).sub ((other_smooth y).const_mul _)
lemma rot_pd(i j:Idx)(y:Chart):partDeriv (rot i) y j=skew i j:=by
 unfold rot
 rw [pd_sub _ _ _ _ ((smooth_num y).const_mul _) ((other_smooth y).const_mul _),
    pd_const _ _ _ _ (smooth_num y),pd_const _ _ _ _ (other_smooth y),pd_num,other_pd]
 fin_cases j <;>norm_num [skew,a,b,pol]

def omega(i:Idx)(y:Chart):ℂ:=4*invPower 2 y*rot i y
def tensor(i j:Idx)(y:Chart):ℂ:=omega i y*omega j y

lemma omega_smooth(i:Idx)(y:Chart):DifferentiableAt ℝ (omega i) y:=by
 unfold omega;exact ((smooth_inv 2 y).const_mul _).mul (rot_smooth i y)
lemma omega_pd(i j:Idx)(y:Chart):
 partDeriv (omega i) y j=4*invPower 2 y*skew i j-16*zc j y*invPower 3 y*rot i y:=by
 unfold omega
 rw [pd_mul _ _ _ _ ((smooth_inv 2 y).const_mul _) (rot_smooth i y),rot_pd,
  pd_const _ _ _ _ (smooth_inv 2 y),pd_invPower]
 norm_num
 ring

def numA(x:Fin 5→ℝ):ℂ:=(x 0:ℂ)+I*(x 1:ℂ)
def numB(x:Fin 5→ℝ):ℂ:=(x 2:ℂ)+I*(x 3:ℂ)
def originalCov(y:Chart)(i:Idx):ℂ:=
 numA (stereo y).2*numB (sVel y (coordE i)).2-
 numB (stereo y).2*numA (sVel y (coordE i)).2

theorem actual_pullback(y:Chart)(i:Idx):originalCov y i=omega i y:=by
 unfold originalCov numA numB stereo sVel omega invPower
 rw [den_real]
 have D:den y=1+∑j:Idx,y j^2:=by unfold den δdot;simp [pow_two]
 rw [←D]
 unfold rot numerator otherNum zc
 simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
 push_cast
 fin_cases i <;>norm_num [coordE,a,b] <;>field_simp [(den_pos y).ne'] <;>ring

theorem tensor_nonzero:tensor 2 2 (coordE 0)=1:=by
 norm_num [tensor,omega,rot,invPower,denominator,numerator,otherNum,zc,a,b,coordE,Fin.sum_univ_five]

#print axioms actual_pullback
#print axioms tensor_nonzero
end AdS5CFT4.Protected.KK.InternalTT
