import AdS5CFT4.SUSY.RankWeakDisplacement
import AdS5CFT4.SUSY.N4ScalarHeatHessian
/-! Full previously derived noncommuting scalar Hessian, not the
restricted one-variable potential alone. The selected Nahm
collective direction is an actual eigenvector including the
curvature mixing term; gauge-fixing and linear gauge current vanish. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankWeakDisplacement
open Matrix BigOperators AdS5CFT4.Gauge
open AdS5CFT4.Localization.RankJumpNahm (M X Y Z XY YZ ZX)
open AdS5CFT4.SUSY.ScalarHeat (actualHessOp curvB dB)
def R(k:ℕ):Fin 3→M k:=![X k,Y k,Z k]
private lemma bscale(A B:M k)(x y:ℂ):
 bracket (x•A) (y•B)=(x*y) • bracket A B:=by
 unfold bracket
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub]
 rw [mul_comm y x]
private lemma b0l(A:M k):bracket 0 A=0:=by simp [bracket]
private lemma b0r(A:M k):bracket A 0=0:=by simp [bracket]
private lemma bxx(A:M k):bracket A A=0:=by unfold bracket;abel
private lemma bxy(k:ℕ):bracket (X k) (Y k)=Complex.I • Z k:=XY
private lemma byz(k:ℕ):bracket (Y k) (Z k)=Complex.I • X k:=YZ
private lemma bzx(k:ℕ):bracket (Z k) (X k)=Complex.I • Y k:=ZX
private lemma flip(A B:M k):bracket A B= -bracket B A:=by unfold bracket;abel
private lemma byx(k:ℕ):bracket (Y k) (X k)=(-Complex.I) • Z k:=by rw [flip,bxy,neg_smul]
private lemma bzy(k:ℕ):bracket (Z k) (Y k)=(-Complex.I) • X k:=by rw [flip,byz,neg_smul]
private lemma bxz(k:ℕ):bracket (X k) (Z k)=(-Complex.I) • Y k:=by rw [flip,bzx,neg_smul]
private lemma bleft(A B:M k)(s:ℂ):bracket (s•A) B=s•bracket A B:=by
 unfold bracket;simp [Matrix.smul_mul,Matrix.mul_smul,smul_sub]
private lemma bright(A B:M k)(s:ℂ):bracket A (s•B)=s•bracket A B:=by
 unfold bracket;simp [Matrix.smul_mul,Matrix.mul_smul,smul_sub]
private lemma bneg(A B:M k):bracket A (-B)= -bracket A B:=by unfold bracket;noncomm_ring
lemma true_pair(k:ℕ)(i j:Fin 3):
 bracket (R k j) (bracket (R k j) (R k i))=if i=j then 0 else R k i:=by
 fin_cases i <;>fin_cases j <;>
  simp [R,bxx,bxy,byz,bzx,byx,bzy,bxz,bright,smul_smul,Complex.I_mul_I,b0l,b0r,bneg]
lemma true_mix(A B:M k):
 bracket (bracket A B) B=bracket B (bracket B A):=by unfold bracket;noncomm_ring
theorem true_full_hessian(k:ℕ)(f u:ℂ)(i:Fin 3):
 actualHessOp (fun j=>f•R k j) (fun j=>u•R k j) i=
    (6*f^2*u) • R k i:=by
 unfold actualHessOp dB curvB
 simp only [bscale,bright,bleft,smul_smul,true_mix,true_pair]
 fin_cases i <;>simp [Fin.sum_univ_three] <;>
  ext a b <;>simp [Matrix.add_apply,Matrix.smul_apply,two_smul] <;>ring
theorem gauge_fix_current_zero(k:ℕ)(f u:ℂ)(i:Fin 3):
 bracket (f•R k i) (u•R k i)=0:=by rw [bscale,bxx,smul_zero]
def allSix(k:ℕ)(f:ℂ):Fin 3⊕Fin 3→M k:=Sum.elim (fun i=>f•R k i) (fun _=>0)
theorem six_scalar_hessian(k:ℕ)(f u:ℂ)(i:Fin 3⊕Fin 3):
 actualHessOp (allSix k f) (allSix k u) i=(6*f^2)•allSix k u i:=by
 rcases i with i|i
 · change _=(6*f^2)•(u•R k i)
   have H:=true_full_hessian k f u i
   unfold actualHessOp dB curvB at H ⊢
   simp only [Fintype.sum_sum_type,allSix,Sum.elim_inl,Sum.elim_inr,b0l,b0r,Finset.sum_const_zero,add_zero,smul_smul] at H ⊢
   exact H
 · simp only [actualHessOp,dB,curvB,Fintype.sum_sum_type,allSix,Sum.elim_inl,Sum.elim_inr,b0l,b0r,Finset.sum_const_zero,zero_add,add_zero,smul_zero]
#print axioms true_full_hessian
#print axioms six_scalar_hessian
#print axioms gauge_fix_current_zero
end AdS5CFT4.SUSY.RankWeakDisplacement
