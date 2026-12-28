import AdS5CFT4.SUSY.PPWaveDynamicCurrent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! For each selected real outgoing dynamical spinor α, the
eight actual SO8 γ^I rows form an orthonormal rotation of
the positive-chiral fermion species. The additional Π
rotation is also orthogonal. This turns exactly the physical
Q^{-1}_α zero-mode density into a sum of eight independent
canonical supersymmetric harmonic-oscillator charges, not
an identity assumed on a generic set of degenerate modes. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open PestunLocal (I8)
set_option backward.isDefEq.respectTransparency true
def Rrow(α:I8):M8:=fun i a=>gBar i α a
lemma R_prod(α i j:I8):(Rrow α*(Rrow α)ᵀ) i j=(g i*g j) (true,α) (true,α):=by
 rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]
 have Z:(∑a:I8,g i (true,α) (true,a)*g j (true,a) (true,α))=0:=by
  apply Finset.sum_eq_zero;intro a _
  rw [g_same_chiral_zero i α a true,zero_mul]
 rw [Z,zero_add]
 apply Finset.sum_congr rfl;intro a _
 change g i (true,α) (false,a)*g j (true,α) (false,a)=
        g i (true,α) (false,a)*g j (false,a) (true,α)
 have E:=congrFun (congrFun (g_sym j) (false,a)) (true,α)
 rw [Matrix.transpose_apply] at E
 rw [E]
lemma Rrow_ortho(α:I8):Rrow α*(Rrow α)ᵀ=1:=by
 apply Matrix.ext;intro i j
 rw [R_prod]
 by_cases E:i=j
 · subst j;rw [g_sq];simp [Matrix.one_apply]
 · have H:=g_anti E
   have A:=congrFun (congrFun H (true,α)) (true,α)
   have B:(g i*g j) (true,α) (true,α)=(g j*g i) (true,α) (true,α):=by
     have J:(g i*g j)ᵀ=g j*g i:=by rw [Matrix.transpose_mul,g_sym,g_sym]
     exact congrFun (congrFun J (true,α)) (true,α)
   simp only [Matrix.neg_apply] at A
   rw [←B] at A
   have G:(g i*g j) (true,α) (true,α)=0:=by linarith
   rw [G,Matrix.one_apply,if_neg E]
lemma Rrow_inverse(α:I8):(Rrow α)ᵀ*Rrow α=1:=mul_eq_one_comm.mp (Rrow_ortho α)
lemma RPi_ortho(α:I8):(Rrow α*PiCh)*(Rrow α*PiCh)ᵀ=1:=by
 rw [Matrix.transpose_mul,PiCh_sym,←mul_assoc,mul_assoc (Rrow α) PiCh PiCh,PiCh_square,mul_one,Rrow_ortho]
lemma RPi_inverse(α:I8):(Rrow α*PiCh)ᵀ*(Rrow α*PiCh)=1:=mul_eq_one_comm.mp (RPi_ortho α)
lemma actual_row_coeff{E:Type*}[AddCommGroup E][Module ℝ E]
 (α:I8)(x:X8)(u:I8→E):
 act (slash x) u α=∑i,x i • act (Rrow α) u i:=by
 simp only [act,slash,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_smul,Finset.smul_sum,smul_smul,Rrow]
 rw [Finset.sum_comm]
theorem original_to_rotated{E:Type*}[AddCommGroup E][Module ℝ E]
 (α:I8)(m:ℝ)(x p:X8)(u v:I8→E):
 current1 0 m x p 0 u v α=
 (∑i,p i • act (Rrow α) u i)-m • (∑i,x i • act (Rrow α*PiCh) v i):=by
 simp only [current1,zero_smul,sub_zero,Pi.sub_apply,Pi.smul_apply,actual_row_coeff,act_mul]
#print axioms Rrow_ortho
#print axioms RPi_ortho
#print axioms original_to_rotated
end AdS5CFT4.SUSY.PPWaveDynamical
