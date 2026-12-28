import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
import Mathlib.LinearAlgebra.Matrix.Trace
noncomputable section
namespace AdS5CFT4.Protected.OddQuartic
open Matrix Finset
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]{n:ℕ}
abbrev M(n:ℕ):=Matrix (Fin n) (Fin n) ℂ
def D(n:ℕ):ℂ:=(n:ℂ)^2-1
def comm(X Y:M n):M n:=X*Y-Y*X
/-- Historical SU trace-basis resolution, explicit input. No quartic norm assumed. -/
structure Frame(e:ι→M n):Prop where
 herm:∀a,(e a)ᴴ=e a
 traceless:∀a,(e a).trace=0
 pair:∀a b,(e a*e b).trace=if a=b then 1 else 0
 card:(Fintype.card ι:ℂ)=D n
 dual:∀A B:M n,(∑a:ι,(A*e a).trace*(e a*B).trace)=(A*B).trace-A.trace*B.trace/(n:ℂ)
 sandwich:∀X:M n,(∑a:ι,e a*X*e a)=X.trace • (1:M n)-(n:ℂ)⁻¹ • X
lemma trace_comm(X Y:M n):(comm X Y).trace=0:=by simp [comm,Matrix.trace_sub,Matrix.trace_mul_comm X Y]
lemma cyc_comm(X Y Z:M n):(X*comm Y Z).trace=(comm X Y*Z).trace:=by
 simp only [comm,mul_sub,sub_mul,Matrix.trace_sub]
 rw [show X*(Y*Z)=X*Y*Z by noncomm_ring,show (Y*X)*Z=Y*(X*Z) by noncomm_ring,Matrix.trace_mul_comm Y (X*Z)]
 simp [Matrix.mul_assoc]
lemma squareSum(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):(∑a:ι,e a*e a)=(D n/(n:ℂ)) • (1:M n):=by
 have E:=G.sandwich (1:M n)
 simp only [Matrix.mul_one,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat,←sub_smul] at E
 rw [E];congr 1;unfold D;field_simp [hn] <;>ring
lemma inner_comm_sew(e:ι→M n)(G:Frame e)(A B:M n)(c:ι):
 (∑d:ι,(A*comm (e c) (e d)).trace*(B*comm (e c) (e d)).trace)= (comm A (e c)*comm B (e c)).trace:=by
 simp_rw [cyc_comm A,cyc_comm B,Matrix.trace_mul_comm (comm B (e c)),G.dual,trace_comm]
 ring
lemma cc_trace(A B X:M n):(comm A X*comm B X).trace=(A*(X*B*X)).trace+(B*(X*A*X)).trace-(A*(X*X)*B).trace-(A*B*(X*X)).trace:=by
 simp only [comm,sub_mul,mul_sub,Matrix.trace_sub]
 rw [show X*A*(B*X)=X*(A*B*X) by noncomm_ring,Matrix.trace_mul_comm X (A*B*X),show X*A*(X*B)=(X*A*X)*B by noncomm_ring,Matrix.trace_mul_comm (X*A*X) B]
 simp [Matrix.mul_assoc] <;>ring
theorem actual_comm_sew(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0)(A B:M n):
 (∑c:ι,∑d:ι,(A*comm (e c) (e d)).trace*(B*comm (e c) (e d)).trace)=2*A.trace*B.trace-2*(n:ℂ)*(A*B).trace:=by
 simp_rw [inner_comm_sew e G,cc_trace]
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 rw [←Matrix.trace_sum,←Matrix.mul_sum,←Matrix.trace_sum,←Matrix.mul_sum,G.sandwich,G.sandwich]
 rw [←Matrix.trace_sum,←Matrix.sum_mul,←Matrix.mul_sum,squareSum e G hn,←Matrix.trace_sum,←Matrix.mul_sum,squareSum e G hn]
 simp [mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_mul_comm B A,smul_eq_mul]
 unfold D;field_simp [hn] <;>ring
lemma parallel(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):
 (∑a:ι,∑b:ι,(e b*e a*(e a*e b)).trace)=(D n)^2/(n:ℂ):=by
 rw [Finset.sum_comm]
 have H(b:ι):(∑a:ι,(e b*e a*(e a*e b)).trace)=D n/(n:ℂ):=by
   simp_rw [show ∀a:ι,e b*e a*(e a*e b)=e b*(e a*e a)*e b by intro a;noncomm_ring]
   rw [←Matrix.trace_sum,←Matrix.sum_mul,←Matrix.mul_sum,squareSum e G hn]
   simp [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,G.pair,smul_eq_mul]
 simp_rw [H];simp [sum_const,nsmul_eq_mul,G.card];ring
lemma alternating(e:ι→M n)(G:Frame e):
 (∑a:ι,∑b:ι,(e b*e a*(e b*e a)).trace)= -(D n)/(n:ℂ):=by
 rw [Finset.sum_comm]
 have H(b:ι):(∑a:ι,(e b*e a*(e b*e a)).trace)= -(1:ℂ)/(n:ℂ):=by
   simp_rw [show ∀a:ι,e b*e a*(e b*e a)=e b*(e a*e b*e a) by intro a;noncomm_ring]
   rw [←Matrix.trace_sum,←Matrix.mul_sum,G.sandwich]
   simp [G.traceless,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,G.pair,smul_eq_mul,div_eq_mul_inv]
 simp_rw [H];simp [sum_const,nsmul_eq_mul,G.card];ring
lemma pair_overlap(e:ι→M n)(G:Frame e):
 (∑a:ι,∑b:ι,(e b*e a).trace*(e a*e b).trace)=D n:=by
 simp_rw [G.pair]
 simp [eq_comm,G.card]
def coefficient(e:ι→M n)(a b c d:ι):ℂ:=(e a*e b*comm (e c) (e d)).trace
lemma conj_coeff(e:ι→M n)(G:Frame e)(a b c d:ι):conj (coefficient e a b c d)= -coefficient e b a c d:=by
 unfold coefficient;change star (e a*e b*comm (e c) (e d)).trace=_
 rw [←Matrix.trace_conjTranspose]
 simp only [Matrix.conjTranspose_mul,comm,Matrix.conjTranspose_sub,G.herm]
 rw [show (e d*e c-e c*e d)*(e b*e a)= -((e c*e d-e d*e c)*(e b*e a)) by noncomm_ring,Matrix.trace_neg,Matrix.trace_mul_comm]
theorem actual_color_norm(e:ι→M n)(G:Frame e)(hn:(n:ℂ)≠0):
 (∑a:ι,∑b:ι,∑c:ι,∑d:ι,conj (coefficient e a b c d)*(coefficient e a b c d+coefficient e b a c d))=2*D n*(D n-3):=by
 simp_rw [conj_coeff e G,mul_add,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
 unfold coefficient
 simp_rw [actual_comm_sew e G hn]
 have E(a b:ι):(e b*e a).trace*(e b*e a).trace=(e b*e a).trace*(e a*e b).trace:=by rw [Matrix.trace_mul_comm (e b) (e a)]
 simp only [Finset.sum_sub_distrib]
 simp_rw [mul_assoc (2:ℂ), E, ←Finset.mul_sum]
 have P:=parallel e G hn
 have A:=alternating e G
 simp only [Matrix.mul_assoc] at P A ⊢
 rw [pair_overlap e G,P,A]
 field_simp [hn];ring
#print axioms actual_comm_sew
#print axioms actual_color_norm
end AdS5CFT4.Protected.OddQuartic
