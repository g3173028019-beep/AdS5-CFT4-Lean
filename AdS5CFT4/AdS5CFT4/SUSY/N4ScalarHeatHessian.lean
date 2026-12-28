import AdS5CFT4.Gauge.Connection
import Mathlib.Tactic
/-! Actual constant Hermitian matrix potential's quadratic
expansion around arbitrary, possibly noncommuting scalar
backgrounds. Here the Euclidean Hermitian convention is
−1/4 Tr [B_i,B_j]^2, and the background Feynman gauge-fixing
potential is −1/2 Tr(Σ [B_i,A_i])². No commuting/background
equations of motion assumed. Any finite label type may be
used; the physical extension has ten slots with the four
external constant background entries zero. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators AdS5CFT4.Gauge
variable {N:ℕ}{ι:Type*}[Fintype ι]
abbrev CMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
notation "tr" => Matrix.trace
def dB(B:ι→CMat N)(i:ι)(A:CMat N):CMat N:=bracket (B i) A
def curvB(B:ι→CMat N)(i j:ι):CMat N:=bracket (B i) (B j)
def linearF(B A:ι→CMat N)(i j:ι):CMat N:=dB B i (A j)-dB B j (A i)
def quadraticF(A:ι→CMat N)(i j:ι):CMat N:=bracket (A i) (A j)
lemma dB_trace_skew(B:ι→CMat N)(i:ι)(A C:CMat N):
 tr (dB B i A*C)= -tr (A*dB B i C):=by
 unfold dB bracket
 rw [sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.mul_assoc (B i)]
 rw [Matrix.trace_mul_comm (B i)]
 simp only [Matrix.mul_assoc]
 ring
lemma dB_jacobi(B:ι→CMat N)(i j:ι)(A:CMat N):
 dB B i (dB B j A)-dB B j (dB B i A)=bracket (curvB B i j) A:=by
 unfold dB curvB bracket
 noncomm_ring

def bareHess(B A:ι→CMat N):ℂ:=
 (-1/4:ℂ)*∑i:ι,∑j:ι,tr (linearF B A i j*linearF B A i j)+
 (-1/2:ℂ)*∑i:ι,∑j:ι,tr (curvB B i j*quadraticF A i j)
def fixHess(B A:ι→CMat N):ℂ:=(-1/2:ℂ)*tr ((∑i:ι,dB B i (A i))*(∑j:ι,dB B j (A j)))
def gaugeFixedHess(B A:ι→CMat N):ℂ:=bareHess B A+fixHess B A
lemma actual_linearF_square(B A:ι→CMat N):
 (∑i:ι,∑j:ι,tr (linearF B A i j*linearF B A i j))=
  2*(∑i:ι,∑j:ι,tr (dB B i (A j)*dB B i (A j)))-
  2*(∑i:ι,∑j:ι,tr (dB B i (A j)*dB B j (A i))):=by
 unfold linearF
 simp only [sub_mul,mul_sub,Matrix.trace_sub,Finset.sum_sub_distrib]
 have E:(∑i:ι,∑j:ι,tr (dB B j (A i)*dB B j (A i)))=
   ∑i:ι,∑j:ι,tr (dB B i (A j)*dB B i (A j)):=Finset.sum_comm
 have F:(∑i:ι,∑j:ι,tr (dB B j (A i)*dB B i (A j)))=
   ∑i:ι,∑j:ι,tr (dB B i (A j)*dB B j (A i)):=Finset.sum_comm
 rw [E,F]
 ring
lemma actual_fix_square(B A:ι→CMat N):
 fixHess B A=(-1/2:ℂ)*∑i:ι,∑j:ι,tr (dB B i (A i)*dB B j (A j)):=by
 unfold fixHess
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
 rw [Finset.sum_comm]
lemma curvature_pair(B A:ι→CMat N)(i j:ι):
 tr (curvB B i j*quadraticF A i j)= -tr (A i*bracket (curvB B i j) (A j)):=by
 unfold quadraticF bracket
 simp only [mul_sub,Matrix.trace_sub,←Matrix.mul_assoc]
 have H:tr (curvB B i j*A i*A j)=tr (A i*A j*curvB B i j):=by
  rw [Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
 have K:tr (curvB B i j*A j*A i)=tr (A i*curvB B i j*A j):=Matrix.trace_mul_cycle _ _ _
 rw [H,K]
 ring

lemma derivative_square_diagonal(B A:ι→CMat N):
 (∑i:ι,∑j:ι,tr (dB B i (A j)*dB B i (A j)))=
 -(∑i:ι,∑j:ι,tr (A j*dB B i (dB B i (A j)))):=by
 simp_rw [dB_trace_skew,Finset.sum_neg_distrib]
lemma derivative_cross_pair(B A:ι→CMat N):
 (∑i:ι,∑j:ι,tr (dB B i (A j)*dB B j (A i)))-
 (∑i:ι,∑j:ι,tr (dB B i (A i)*dB B j (A j)))=
 ∑i:ι,∑j:ι,tr (A i*bracket (curvB B i j) (A j)):=by
 simp_rw [dB_trace_skew,Finset.sum_neg_distrib]
 have E:(∑i:ι,∑j:ι,tr (A j*dB B i (dB B j (A i))))=
   ∑i:ι,∑j:ι,tr (A i*dB B j (dB B i (A j))):=Finset.sum_comm
 rw [E,sub_neg_eq_add,add_comm,←sub_eq_add_neg]
 simp only [←Finset.sum_sub_distrib,←Matrix.trace_sub,←mul_sub,dB_jacobi]
def actualHessOp(B A:ι→CMat N)(i:ι):CMat N:=
 (∑j:ι,dB B j (dB B j (A i)))+(2:ℂ) • ∑j:ι,bracket (curvB B i j) (A j)
theorem actual_gauge_fixed_hessian(B A:ι→CMat N):
 gaugeFixedHess B A=(1/2:ℂ)*∑i:ι,tr (A i*actualHessOp B A i):=by
 unfold gaugeFixedHess bareHess
 rw [actual_linearF_square,actual_fix_square,derivative_square_diagonal]
 simp_rw [curvature_pair,Finset.sum_neg_distrib]
 have H:=derivative_cross_pair B A
 have E:(∑i:ι,∑j:ι,tr (A j*dB B i (dB B i (A j))))=
   ∑i:ι,∑j:ι,tr (A i*dB B j (dB B j (A i))):=Finset.sum_comm
 rw [E]
 unfold actualHessOp
 simp only [mul_add,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_add,
  Matrix.trace_smul,smul_eq_mul,Finset.sum_add_distrib]
 simp only [←Finset.mul_sum]
 linear_combination H/2
#print axioms actual_gauge_fixed_hessian
end AdS5CFT4.SUSY.ScalarHeat
