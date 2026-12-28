import AdS5CFT4.SUSY.N4ScalarHeatClifford
/-! Exact spin contractions of the selected constant scalar
background curvature, retaining arbitrary finite colour matrices.
There are four external vector labels and six internal scalar
labels (ten real bosonic components). The internal Clifford
trace is eight, with two 4d spinor copies in the full complexified
MW heat trace, handled separately. No commuting F_{ij} assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators AdS5CFT4.SUSY.TwoLoop
open scoped Matrix Kronecker
variable {κ:Type*}[Fintype κ][DecidableEq κ]
abbrev ColorM(κ:Type*):=Matrix κ κ ℂ
abbrev V10:=Fin 4⊕SixAxis
abbrev Curv(κ:Type*):=SixAxis→SixAxis→ColorM κ
def eV(i j:SixAxis):Matrix V10 V10 ℂ:=Matrix.single (.inr i) (.inr j) 1
lemma trace_eV(i j:SixAxis):(eV i j).trace=delta i j:=by
 unfold eV delta
 by_cases h:i=j
 · subst j;simp [Matrix.trace_single_eq_same]
 · rw [Matrix.trace_single_eq_of_ne];simp [h]
   exact fun H=>h (Sum.inr.inj H)
lemma trace_eV_pair(i j k l:SixAxis):(eV i j*eV k l).trace=delta j k*delta i l:=by
 unfold eV delta
 rw [Matrix.trace_single_mul]
 simp [Matrix.single_apply,ite_and,ite_mul,mul_ite,eq_comm]
 split_ifs <;>rfl
-- The spin matrix is paired with the actual colour slot only via Kronecker.
def vSpin(R:Curv κ):Matrix (V10×κ) (V10×κ) ℂ:=∑i:SixAxis,∑j:SixAxis,eV i j ⊗ₖ R i j
def fSpin(R:Curv κ):Matrix (Spin8×κ) (Spin8×κ) ℂ:=∑i:SixAxis,∑j:SixAxis,(γ i*γ j) ⊗ₖ R i j
def colorNorm(R:Curv κ):ℂ:=∑i:SixAxis,∑j:SixAxis,(R i j*R i j).trace
lemma trace_flip(R:Curv κ)(sk:∀i j,R j i= -R i j)(i j:SixAxis):
 (R i j*R j i).trace=-(R i j*R i j).trace:=by rw [sk i j,Matrix.mul_neg,Matrix.trace_neg]

lemma trace_vSpin_zero(R:Curv κ)(diag:∀i,R i i=0):
 (vSpin R).trace=0:=by
 unfold vSpin
 simp only [Matrix.trace_sum,Matrix.trace_kronecker,trace_eV,delta,ite_mul,zero_mul,one_mul]
 simp [diag]
lemma trace_fSpin_zero(R:Curv κ)(diag:∀i,R i i=0):
 (fSpin R).trace=0:=by
 unfold fSpin
 simp only [Matrix.trace_sum,Matrix.trace_kronecker,trace_gamma_pair,delta,mul_ite,mul_one,mul_zero,
  ite_mul,zero_mul]
 simp [diag]
lemma trace_vSpin_scalar(R:Curv κ)(S:ColorM κ)(diag:∀i,R i i=0):
 (((1:Matrix V10 V10 ℂ) ⊗ₖ S)*vSpin R).trace=0:=by
 unfold vSpin
 simp only [Matrix.mul_sum,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_sum,
  Matrix.trace_kronecker,trace_eV,delta,ite_mul,zero_mul,one_mul]
 simp [diag]
lemma trace_fSpin_scalar(R:Curv κ)(S:ColorM κ)(diag:∀i,R i i=0):
 (((1:M8) ⊗ₖ S)*fSpin R).trace=0:=by
 unfold fSpin
 simp only [Matrix.mul_sum,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_sum,
  Matrix.trace_kronecker,trace_gamma_pair,delta,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
 simp [diag]
lemma swap_four_sums(f:SixAxis→SixAxis→SixAxis→SixAxis→ℂ):
 (∑k:SixAxis,∑l:SixAxis,∑i:SixAxis,∑j:SixAxis,f i j k l)=
  ∑i:SixAxis,∑j:SixAxis,∑k:SixAxis,∑l:SixAxis,f i j k l:=by
 calc
  _=∑p:SixAxis×SixAxis,∑q:SixAxis×SixAxis,f q.1 q.2 p.1 p.2:=by simp [Fintype.sum_prod_type]
  _=∑q:SixAxis×SixAxis,∑p:SixAxis×SixAxis,f q.1 q.2 p.1 p.2:=Finset.sum_comm
  _=_:=by simp [Fintype.sum_prod_type]
lemma color_contraction_diag(R:Curv κ)(diag:∀i,R i i=0):
 (∑i:SixAxis,∑j:SixAxis,∑k:SixAxis,∑l:SixAxis,
  (delta i j*delta k l)*(R i j*R k l).trace)=0:=by
 unfold delta
 simp [ite_mul,mul_ite,diag]
lemma color_contraction_same(R:Curv κ):
 (∑i:SixAxis,∑j:SixAxis,∑k:SixAxis,∑l:SixAxis,
   (delta i k*delta j l)*(R i j*R k l).trace)=colorNorm R:=by
 unfold delta colorNorm
 simp only [ite_mul,mul_ite,one_mul,mul_zero,zero_mul]
 simp
lemma color_contraction_flip(R:Curv κ)(sk:∀i j,R j i= -R i j):
 (∑i:SixAxis,∑j:SixAxis,∑k:SixAxis,∑l:SixAxis,
   (delta i l*delta j k)*(R i j*R k l).trace)= -colorNorm R:=by
 unfold colorNorm
 have E(i j:SixAxis):
   (∑k:SixAxis,∑l:SixAxis,(delta i l*delta j k)*(R i j*R k l).trace)=(R i j*R j i).trace:=by
  unfold delta
  simp [ite_mul,mul_ite]
 simp only [E,trace_flip R sk,Finset.sum_neg_distrib]
theorem trace_vSpin_square(R:Curv κ)(sk:∀i j,R j i= -R i j):
 (vSpin R*vSpin R).trace= -colorNorm R:=by
 unfold vSpin
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,←Matrix.mul_kronecker_mul,
   Matrix.trace_kronecker,trace_eV_pair]
 rw [swap_four_sums]
 rw [←color_contraction_flip R sk]
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro k _
 apply Finset.sum_congr rfl;intro l _
 ring
theorem trace_fSpin_square(R:Curv κ)(sk:∀i j,R j i= -R i j)(diag:∀i,R i i=0):
 (fSpin R*fSpin R).trace= -16*colorNorm R:=by
 unfold fSpin
 simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,←Matrix.mul_kronecker_mul,
   Matrix.trace_kronecker,←Matrix.mul_assoc,trace_gamma_four]
 rw [swap_four_sums]
 simp only [mul_add,mul_sub,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
 have E1:=color_contraction_diag R diag
 have E2:=color_contraction_same R
 have E3:=color_contraction_flip R sk
 have M(a b:SixAxis→SixAxis→SixAxis→SixAxis→ℂ):
   (∑i:SixAxis,∑j:SixAxis,∑k:SixAxis,∑l:SixAxis,(8*a i j k l)*b i j k l)=
      8*(∑i:SixAxis,∑j:SixAxis,∑k:SixAxis,∑l:SixAxis,a i j k l*b i j k l):=by
  simp only [Finset.mul_sum,mul_assoc]
 rw [M (fun i j k l=>delta i j*delta k l) (fun i j k l=>(R i j*R k l).trace),
     M (fun i j k l=>delta i k*delta j l) (fun i j k l=>(R i j*R k l).trace),
     M (fun i j k l=>delta i l*delta j k) (fun i j k l=>(R i j*R k l).trace),E1,E2,E3]
 ring
#print axioms trace_vSpin_square
#print axioms trace_fSpin_square
#print axioms trace_vSpin_scalar
#print axioms trace_fSpin_scalar
end AdS5CFT4.SUSY.ScalarHeat
