import AdS5CFT4.Localization.BPSTWeylSpin
import Mathlib.Tactic.Module

/-! Genuine 4d Euclidean Weyl coefficient cancellations for the
selected SU(2) BPST instanton. Reuse the independent regular-gauge
connection and Weyl basis of Localization.BPSTWeylSpin. This is
not the Pomeron BPST trajectory and not the bulk AdS dilatino Dirac
equation. Both chirality blocks and the original color ε are used. -/
noncomputable section
open scoped Matrix BigOperators
namespace AdS5CFT4.SUSY.BPSTGaugino
open AdS5CFT4.Localization.BPSTConnection AdS5CFT4.Localization.BPSTWeylSpin
open AdS4CFT3.OneLoop.Frame (eps)
def qa (a:Fin 3):M:=sig a.castSucc

lemma cross_reduce (a:Fin 3)(x:Fin 3→ℝ)(v:Fin 3→M):
 (∑ b:Fin 3,∑ c:Fin 3,((eps a b c*x b:ℝ):ℂ) • v c)=
 ((x (a+1):ℝ):ℂ) • v (a+2)-((x (a+2):ℝ):ℂ) • v (a+1):=by
 fin_cases a <;>norm_num [eps,Fin.sum_univ_three,Fin.add_def,Fin.ofNat,neg_smul,sub_eq_add_neg,add_comm]

lemma bar_eta (b:Fin 3)(j:Fin 4):
 (∑i:Fin 4,((eta b i j:ℝ):ℂ) • bar i)= -(bar j*qa b):=by
 ext k l
 fin_cases b <;>fin_cases j <;>fin_cases k <;>fin_cases l <;>
 norm_num [qa,bar,sig,eta,eps,Fin.ofNat,Fin.sum_univ_four,Fin.sum_univ_two,
   Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Complex.I_mul_I]

lemma qa_cyclic (a:Fin 3):qa (a+1)*qa (a+2)= -qa a ∧ qa (a+2)*qa (a+1)=qa a:=by
 fin_cases a <;>constructor <;>ext k l <;>fin_cases k <;>fin_cases l <;>
 norm_num [qa,sig,Fin.add_def,Fin.ofNat,Fin.sum_univ_two,Matrix.mul_apply,Complex.I_mul_I]

/-- Exact coefficient of each of the four independent coordinates
in the original nonabelian regular-gauge term of the Weyl equation. -/
theorem color_spin (a:Fin 3)(j:Fin 4):
 (∑ i:Fin 4,∑ b:Fin 3,∑ c:Fin 3,
    ((eps a b c*eta b i j:ℝ):ℂ) • (bar i*qa c))=
 (2:ℂ) • (bar j*qa a):=by
 simp_rw [cross_reduce]
 rw [Finset.sum_sub_distrib]
 simp_rw [←Matrix.smul_mul]
 rw [←Finset.sum_mul,←Finset.sum_mul,bar_eta,bar_eta]
 have H1:-(bar j*qa (a+1))*qa (a+2)=bar j*qa a:=by
  rw [neg_mul,mul_assoc,(qa_cyclic a).1,mul_neg,neg_neg]
 have H2:-(bar j*qa (a+2))*qa (a+1)= -(bar j*qa a):=by
  rw [neg_mul,mul_assoc,(qa_cyclic a).2]
 rw [H1,H2,sub_neg_eq_add,two_smul,add_mul]

/-- Extra derivative of the conformal Killing-spinor numerator. -/
theorem numerator_spin (a:Fin 3):(∑ i:Fin 4,bar i*qa a*sig i)=0:=by
 ext k l
 fin_cases a <;>fin_cases k <;>fin_cases l <;>
 norm_num [qa,bar,sig,Fin.sum_univ_four,Fin.sum_univ_two,
   Matrix.mul_apply,Matrix.one_apply,Complex.I_mul_I] <;>ring_nf <;>norm_num [Complex.I_sq]

def genOpp (i j:Fin 4):M:=(1/4:ℂ) • (bar i*sig j-bar j*sig i)
/-- The opposite Weyl variation is identically zero on the actual
BPST self-dual 't Hooft symbol; contrast represented = 2qa. -/
theorem chirality_zero (a:Fin 3):
 (∑ i:Fin 4,∑ j:Fin 4,((eta a i j:ℝ):ℂ) • genOpp i j)=0:=by
 ext k l
 fin_cases a <;>fin_cases k <;>fin_cases l <;>
 norm_num [genOpp,eta,eps,Fin.ofNat,bar,sig,Fin.sum_univ_four,Fin.sum_univ_two,
   Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Complex.I_mul_I] <;>
 ring_nf <;>norm_num [Complex.I_sq]

theorem qa_unitary (a:Fin 3):(qa a)ᴴ*qa a=1:=by
 have e:bar a.castSucc= -qa a:=by
  fin_cases a <;>simp [bar,qa]
 rw [←show bar a.castSucc=(qa a)ᴴ from bar_adj _,e,neg_mul]
 rw [qa,quaternion_sq,neg_neg]
theorem qa_invertible (a:Fin 3):qa a*qa a= -1:=quaternion_sq a
#print axioms color_spin
#print axioms numerator_spin
#print axioms chirality_zero
#print axioms qa_unitary
end AdS5CFT4.SUSY.BPSTGaugino
