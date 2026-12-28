import AdS5CFT4.SUSY.N4YukawaFlowClifford
/-! The actual Euclidean internal six-dimensional Clifford
operator assembled from the calibrated chiral four-by-four
ρ matrices. The 4d Weyl spin multiplicity is two, so the
complexified ten-slot MW spin trace on internal even products
is exactly twice the full internal eight-spinor trace. The
Euclidean coefficient is a complexified local heat calculation,
not a Euclidean real Majorana condition. -/
noncomputable section
namespace AdS5CFT4.SUSY.ScalarHeat
open Matrix BigOperators AdS5CFT4.SUSY.TwoLoop AdS5CFT4.SUSY.Scalar
open scoped Matrix
abbrev Spin8:=Fin 4⊕Fin 4
abbrev M8:=Matrix Spin8 Spin8 ℂ
def γ(s:SixAxis):M8:=Matrix.fromBlocks 0 (rho s) (rho s)ᴴ 0
lemma rho_reverse_clifford(s t:SixAxis):
 (rho s)ᴴ*rho t+(rho t)ᴴ*rho s=(if s=t then (2:ℂ) else 0) • (1:FourByFour):=by
 have E:=congrArg (fun M:FourByFour=>Mᵀ) (rho_inner_clifford s t)
 simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_smul,Matrix.transpose_one,
   rho_skew,←Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.conjTranspose_neg,
   neg_mul_neg] at E
 simpa only [neg_mul_neg,add_comm] using E
lemma gamma_inner(s t:SixAxis):
 γ s*γ t+γ t*γ s=(if s=t then (2:ℂ) else 0) • (1:M8):=by
 unfold γ
 rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
 simp only [zero_mul,mul_zero,zero_add,add_zero,Matrix.fromBlocks_add,
  rho_inner_clifford,rho_reverse_clifford,←Matrix.fromBlocks_smul]
 by_cases E:s=t <;>ext a b <;>cases a <;>cases b <;>simp [E,Matrix.fromBlocks,Matrix.smul_apply,Matrix.one_apply]
def delta(s t:SixAxis):ℂ:=if s=t then 1 else 0
lemma gamma_cliff(s t:SixAxis):γ s*γ t+γ t*γ s=(2*delta s t) • (1:M8):=by
 rw [gamma_inner]
 by_cases E:s=t <;>simp [delta,E]
lemma gamma_reverse(s t:SixAxis):
 γ t*γ s=(2*delta s t) • (1:M8)-γ s*γ t:=
 eq_sub_of_add_eq' (gamma_cliff s t)
lemma trace_gamma_pair(s t:SixAxis):(γ s*γ t).trace=8*delta s t:=by
 have E:=congrArg Matrix.trace (gamma_cliff s t)
 rw [Matrix.trace_add,Matrix.trace_mul_comm (γ t) (γ s),
  Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Fintype.card_sum,Fintype.card_fin] at E
 linear_combination E/2

theorem trace_gamma_four(i j k l:SixAxis):
 (γ i*γ j*γ k*γ l).trace=
 8*(delta i j*delta k l-delta i k*delta j l+delta i l*delta j k):=by
 let X:ℂ:=(γ i*γ j*γ k*γ l).trace
 have H:X=2*delta i l*(γ j*γ k).trace-(γ i*γ l*γ j*γ k).trace:=by
  unfold X
  rw [←Matrix.trace_mul_comm (γ l) (γ i*γ j*γ k)]
  simp only [←Matrix.mul_assoc]
  rw [gamma_reverse i l,sub_mul,sub_mul,Matrix.trace_sub,Matrix.smul_mul,Matrix.smul_mul,
   Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
 have J:(γ i*γ l*γ j*γ k).trace=
    2*delta j l*(γ i*γ k).trace-(γ i*γ j*γ l*γ k).trace:=by
  rw [Matrix.mul_assoc (γ i) (γ l) (γ j),gamma_reverse j l,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_mul,
    Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  simp only [Matrix.mul_assoc]
 have K:(γ i*γ j*γ l*γ k).trace=2*delta k l*(γ i*γ j).trace-X:=by
  rw [Matrix.mul_assoc (γ i*γ j),gamma_reverse k l,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  unfold X;simp only [Matrix.mul_assoc]
 rw [J,K,trace_gamma_pair,trace_gamma_pair,trace_gamma_pair] at H
 change X=_
 linear_combination H/2
#print axioms gamma_inner
#print axioms trace_gamma_pair
#print axioms trace_gamma_four
end AdS5CFT4.SUSY.ScalarHeat
